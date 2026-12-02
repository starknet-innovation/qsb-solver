import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'research/pqb-ranked/measure'))
import qualify_all as q


class AllUnitsTests(unittest.TestCase):
    def test_all_units_are_separate_and_one_shot(self):
        with tempfile.TemporaryDirectory() as tmp:
            calls=[]
            def runner(gate,result,stage,cuda_arch):
                self.assertEqual(cuda_arch,'86')   # the default stays the published sm86 target
                calls.append(stage);result.mkdir();(result/'result.json').write_text('{"status":"passed"}')
                return dict(status='passed')
            out=Path(tmp)/'new'
            result=q.run(tmp,out,4000,runner=runner,now=lambda:0)
            self.assertEqual(result['status'],'passed');self.assertEqual(calls,list(q.STAGES))
            with self.assertRaises(FileExistsError):q.run(tmp,out,4000,runner=runner,now=lambda:0)

    def test_failed_unit_or_deadline_margin_stops_further_compute(self):
        with tempfile.TemporaryDirectory() as tmp:
            calls=[]
            def runner(gate,result,stage,cuda_arch):
                calls.append(stage);result.mkdir();(result/'result.json').write_text('{"status":"failed"}')
                return dict(status='failed')
            self.assertEqual(q.run(tmp,Path(tmp)/'failed',4000,runner=runner,now=lambda:0)['status'],'failed')
            self.assertEqual(calls,['pinning']);calls.clear()
            self.assertEqual(q.run(tmp,Path(tmp)/'deadline',1000,runner=runner,now=lambda:0)['status'],'failed')
            self.assertEqual(calls,[])

    def test_expected_architecture_is_explicit_and_restricted(self):
        with tempfile.TemporaryDirectory() as tmp:
            seen=[]
            def runner(gate,result,stage,cuda_arch):
                seen.append(cuda_arch);result.mkdir();(result/'result.json').write_text('{"status":"passed"}')
                return dict(status='passed')
            self.assertEqual(q.run(tmp,Path(tmp)/'sm89',4000,'89',runner=runner,now=lambda:0)['status'],'passed')
            self.assertEqual(seen,['89']*len(q.STAGES))
            for bad in ('90','','8.9',89,None):
                with self.subTest(arch=bad),self.assertRaises(ValueError):
                    q.run(tmp,Path(tmp)/'bad',4000,bad,runner=runner,now=lambda:0)
                self.assertFalse((Path(tmp)/'bad').exists())   # refused before the one-shot marker
