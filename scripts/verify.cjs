'use strict'

const { execFileSync } = require('node:child_process')
const { readFileSync, existsSync } = require('node:fs')
const { dirname, resolve } = require('node:path')
const assert = require('node:assert/strict')
const files = execFileSync('git', ['ls-files', '-z'], { encoding: 'utf8' }).split('\0').filter(Boolean)

for (const file of files) {
  if (file.endsWith('.lean')) {
    // Source guard only. Review the actual dependencies of important theorems separately.
    assert.doesNotMatch(readFileSync(file, 'utf8'),
      /\b(sorry|admit|sorryAx)\b|^\s*(?:(?:private|protected)\s+)?axiom\b/m, file)
  }
  if (file.endsWith('.md')) {
    let fence, display = false
    for (const line of readFileSync(file, 'utf8').split(/\r?\n/)) {
      const match = line.match(/^\s*(\x60{3,}|~{3,})/)
      if (match) {
        if (!fence) {
          fence = match[1]
          display = line.trim() === fence + 'math'
        } else if (match[1] === fence) {
          fence = undefined
          display = false
        }
        continue
      }
      if (!fence && line.trim() === '$$') display = !display
      // GitHub can read a comparison as an HTML tag and collapse numbered displays.
      const formulas = display ? [line] : fence ? [] : line.match(/\$[^$]+\$/g) || []
      for (const tex of formulas) {
        assert.doesNotMatch(tex, /\\(?:operatorname|tag)\b|<[A-Za-z]/, file + ' ' + tex)
      }
      if (fence) continue
      for (const [, path] of line.matchAll(/\]\((?![a-z]+:|#)([^)#]+)(?:#[^)]*)?\)/gi)) {
        assert(existsSync(resolve(dirname(file), decodeURIComponent(path))), file + ' missing ' + path)
      }
    }
    assert(!fence && !display, file + ' has an unclosed code or math block')
  }
}

const scripts = files.filter(f => /^experiments\/Frankl\/.*\.cjs$/.test(f))
scripts.push('scripts/audit.cjs')
for (const name of ['binaryDepths', 'fourier11', 'fourier11Audit', 'dropWindows', 'wordCounts',
  'longReturns', 'recordAudit', 'returnGcd']) {
  scripts.push('experiments/OddGreedy/' + name + '.cjs')
}
for (const file of scripts) {
  console.log('Checking', file)
  execFileSync(process.execPath, [file], { stdio: 'inherit' })
}
