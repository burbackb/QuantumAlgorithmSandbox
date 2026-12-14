import { execFile } from 'node:child_process'
import { createServer } from 'vite'

const server = await createServer({ server: { host: '127.0.0.1' } })
try {
  await server.listen()
  const url = server.resolvedUrls.local[0]
  console.log(`Quantum Workbench is running at ${url}`)
  console.log('Close this window to stop the server.')
  execFile(process.env.ComSpec || 'cmd.exe', ['/d', '/c', 'start', '""', url],
    { windowsHide: true, windowsVerbatimArguments: true }, error => {
      if (error) console.log(`Open ${url} in your browser.`)
    })
} catch (error) {
  await server.close()
  throw error
}
