import { execFile } from 'node:child_process'

export function checkLean(source, theorem) {
  return new Promise((resolve, reject) => {
    const child = execFile(process.env.LEAN || 'lean', ['--stdin', '-Dweak.max_memory=768'], {
      timeout: 60000, maxBuffer: 1024 * 1024, windowsHide: true, encoding: 'utf8',
    }, (error, stdout, stderr) => {
      if (error?.code === 'ENOENT') return reject(new Error('Set LEAN to the Lean executable or put lean on PATH.'))
      if (error) return reject(new Error(stdout + stderr || error.message))
      if (theorem) {
        const marker = "'" + theorem + "'"
        const start = stdout.lastIndexOf(marker)
        const report = start < 0 ? '' : stdout.slice(start + marker.length).trim()
        const axioms = /^depends on axioms:\s*\[([^\]]*)\]$/.exec(report)?.[1].split(',').map(a => a.trim())
        const allowed = ['propext', 'Classical.choice', 'Quot.sound']
        if (!(report === 'does not depend on any axioms' || (axioms && axioms.every(a => allowed.includes(a)))))
          return reject(new Error('The theorem has an incomplete proof, an unapproved axiom, or a missing axiom report.'))
      }
      resolve(stdout + stderr)
    })
    child.stdin.on('error', () => {}) // Early exit is reported by execFile.
    child.stdin.end(source)
  })
}
