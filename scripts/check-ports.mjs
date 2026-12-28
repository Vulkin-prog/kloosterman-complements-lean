// Check the local side of the source map without fetching any files.
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {readFileSync, readdirSync, lstatSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {resolve, sep} from 'node:path'

const root = fileURLToPath(new URL('../', import.meta.url))
const tab = readFileSync(resolve(root,'docs/ports.tsv'),'utf8').trimEnd().split('\n')
const [header,...lines] = tab
assert.equal(header,'file\tupstream_file\tupstream_git_blob\tsha256')
const originals = new Map()
const files = new Set()
for (const line of lines) {
  const row = line.split('\t')
  assert.equal(row.length,4)
  const [file,original,blob,digest] = row
  assert(file.startsWith('Conjectures/') && file.endsWith('.lean'))
  assert(original.startsWith('lean/Conjectures/') && original.endsWith('.lean'))
  assert.match(blob,/^[0-9a-f]{40}$/)
  assert.match(digest,/^[0-9a-f]{64}$/)
  assert(!files.has(file))
  files.add(file)
  if (originals.has(original)) assert.equal(originals.get(original),blob)
  originals.set(original,blob)
  const path = resolve(root,file)
  assert(path.startsWith(resolve(root,'Conjectures')+sep) && lstatSync(path).isFile())
  const code = readFileSync(path)
  assert.equal(createHash('sha256').update(code).digest('hex'),digest,file)
  const notice = code.subarray(0,600).toString('utf8')
  assert(notice.includes('9477d40ea322195b6f33fc5c2c8621e7e97704b9'),file)
  assert(notice.includes('SPDX-License-Identifier: Apache-2.0'),file)
}
const lean = readdirSync(resolve(root,'Conjectures'),{recursive:true})
  .filter(x => x.endsWith('.lean')).map(x => 'Conjectures/'+x.split(sep).join('/'))
assert.deepEqual(files,new Set(lean))
console.log('Verified',files.size,'adaptations from',originals.size,'source files.')
