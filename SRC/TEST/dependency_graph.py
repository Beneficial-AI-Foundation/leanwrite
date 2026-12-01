#!/usr/bin/env python3
"""Regression checks for proof dependency extraction and root classification."""
import sys
from pathlib import Path
import unittest
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'TOOLS'))
from spec_dependencies import dependency_graph, validate_classification, parse_extraction


def catalogue(*names):
    return [{'name': n, 'proof': 'LeanWrite.Proofs.' + n} for n in names]


class DependencyGraphTests(unittest.TestCase):
    def test_private_path_and_public_boundary(self):
        raw = {'LeanWrite.Proofs.root': ['_private.LeanWriteProof.Verified.helper'],
               '_private.LeanWriteProof.Verified.helper': ['LeanWrite.Proofs.middle'],
               'LeanWrite.Proofs.middle': ['LeanWrite.Proofs.leaf'],
               'LeanWrite.Proofs.leaf': [], 'LeanWrite.Proofs.isolated': []}
        g = dependency_graph(catalogue('root', 'middle', 'leaf', 'isolated'), raw)
        self.assertEqual([(e['from'], e['to']) for e in g['edges']], [('middle', 'leaf'), ('root', 'middle')])
        self.assertEqual(g['edges'][1]['proof_path'], ['LeanWrite.Proofs.root', '_private.LeanWriteProof.Verified.helper', 'LeanWrite.Proofs.middle'])
        nodes = {n['name']: n for n in g['nodes']}
        self.assertEqual(nodes['isolated']['kind'], 'PRIMARY')
        self.assertEqual(nodes['leaf']['primary_ancestors'], ['root'])
        self.assertEqual((g['primary_count'], g['secondary_count']), (2, 2))
        validate_classification(g['nodes'], g)
        bad = [dict(n) for n in g['nodes']]
        bad[0]['kind'] = 'SECONDARY'
        with self.assertRaisesRegex(RuntimeError, 'classification'):
            validate_classification(bad, g)
        bad = [dict(n) for n in g['nodes']]
        bad[0]['dependencies'] = ['root']
        with self.assertRaisesRegex(RuntimeError, 'Stale catalog'):
            validate_classification(bad, g)

    def test_shared_helper_and_helper_cycle_terminate(self):
        raw = {'LeanWrite.Proofs.a': ['helper'], 'LeanWrite.Proofs.b': ['helper'],
               'helper': ['helper', 'LeanWrite.Proofs.leaf'], 'LeanWrite.Proofs.leaf': []}
        g = dependency_graph(catalogue('a', 'b', 'leaf'), raw)
        leaf = next(n for n in g['nodes'] if n['name'] == 'leaf')
        self.assertEqual(leaf['primary_ancestors'], ['a', 'b'])
        self.assertEqual(leaf['used_by'], ['a', 'b'])

    def test_spec_cycle_rejected(self):
        with self.assertRaisesRegex(RuntimeError, 'Cyclic'):
            dependency_graph(catalogue('a', 'b'), {'LeanWrite.Proofs.a': ['LeanWrite.Proofs.b'], 'LeanWrite.Proofs.b': ['LeanWrite.Proofs.a']})

    def test_incomplete_or_duplicate_extraction_rejected(self):
        with self.assertRaisesRegex(RuntimeError, 'Missing extracted proof'):
            dependency_graph(catalogue('a'), {})
        with self.assertRaisesRegex(RuntimeError, 'Missing extracted helper'):
            dependency_graph(catalogue('a'), {'LeanWrite.Proofs.a': ['missing']})
        row = 'SPEC_DEP {"name":"a","references":[]}\n'
        with self.assertRaisesRegex(RuntimeError, 'Duplicate'):
            parse_extraction(row + row)


if __name__ == '__main__':
    unittest.main()
