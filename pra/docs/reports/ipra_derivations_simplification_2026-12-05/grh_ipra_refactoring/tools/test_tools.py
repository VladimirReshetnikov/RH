#!/usr/bin/env python3
import csv, json, pathlib, tempfile, unittest
import audit_grh as a
import propose_patches as p
class Tests(unittest.TestCase):
    def test_mask(self):
        # Focus on nested comments and preserved offsets; use valid simple string separately.
        text='/- outer /- inner -/ sorry -/\nimport A\n-- sorry\ndef x := "sorry"\ntheorem y := by sorry\n'
        clean=a.mask(text)
        self.assertEqual(len(clean),len(text));self.assertEqual(clean.count('sorry'),1);self.assertIn('import A',clean)
    def test_graph(self):
        with tempfile.TemporaryDirectory() as d:
            root=pathlib.Path(d);scope=root/a.REL;scope.mkdir(parents=True)
            for name,txt in [('A','def oneThing := 1\n'),('B','import '+a.PREFIX+'A\ntheorem test := by sorry\n'),('C','import '+a.PREFIX+'B\n')]:
                (scope/(name+'.lean')).write_text(txt)
            out=root/'out';meta=a.scan(root,out);self.assertEqual(meta['files'],3);self.assertEqual(meta['internal_edges'],2)
            with (out/'modules.csv').open() as f: rows={r['module']:r for r in csv.DictReader(f)}
            self.assertEqual(rows[a.PREFIX+'A']['transitive_dependents'],'2');self.assertEqual(rows[a.PREFIX+'B']['sorry_tokens'],'1')
    def test_candidates(self):
        spec=json.loads((p.HERE/'artifacts/patch_specs.json').read_text())
        for c in spec['candidates']:
            for f in c['files']:
                # Fixture assembled from reviewed anchors; no assertion about actual checkout.
                txt='\n\n'.join(e['before'] for e in f['edits'] for _ in range(e['count']))
                changed=p.transform(txt,f['edits']);self.assertNotEqual(txt,changed)
                for e in f['edits']: self.assertIn(e['after'],changed)
        with self.assertRaises(ValueError): p.transform('bad',[{'label':'x','before':'missing','after':'y'}])
    def test_blob(self):
        self.assertEqual(p.blob_sha(b''),'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391')
if __name__=='__main__':unittest.main()
