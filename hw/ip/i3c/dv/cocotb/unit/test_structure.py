# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Keep tests separately collectable and the runner's list of cases current."""
import ast
from graphlib import TopologicalSorter
from pathlib import Path
import unittest

from run import SUITES

ROOT = Path(__file__).resolve().parents[1]


def imports(tree):
    """Yield static module names and line numbers, including local imports."""
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                yield alias.name, node.lineno
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                yield node.module, node.lineno
            if not node.module or node.module.split(".")[-1] in ("tests", "unit"):
                for alias in node.names:
                    yield alias.name, node.lineno
        elif (isinstance(node, ast.Call) and node.args
              and isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str)):
            func = node.func
            name = func.attr if isinstance(func, ast.Attribute) else getattr(func, "id", None)
            if name in ("import_module", "__import__"):
                yield node.args[0].value, node.lineno


def runnable_imports(tree):
    return [(name, line) for name, line in imports(tree)
            if any(part.startswith("test_") for part in name.split("."))]


class TreeStructureTest(unittest.TestCase):
    def test_import_rule(self):
        self.assertFalse(runnable_imports(ast.parse("from scenario import service")))
        for statement in ("import test_ibi as ib", "from tests import test_ibi",
                          "from tests.test_ibi import f", "from . import test_ibi",
                          "def f():\n    import test_ibi", "import_module('test_ibi')"):
            with self.subTest(statement=statement):
                self.assertTrue(runnable_imports(ast.parse(statement)))

    def test_no_test_module_imports(self):
        for folder in (ROOT, ROOT / "tests", ROOT / "unit"):
            for path in folder.glob("*.py"):
                with self.subTest(file=path.name):
                    self.assertEqual(runnable_imports(ast.parse(path.read_text())), [])

    def test_library_dependencies(self):
        modules = {p.stem: ast.parse(p.read_text()) for p in (ROOT / "tests").glob("*.py")}
        graph = {name: {m for m, _ in imports(tree) if m in modules}
                 for name, tree in modules.items()}
        tuple(TopologicalSorter(graph).static_order())  # Raises CycleError on a cycle.

    def test_case_registration(self):
        found = {}
        for path in (ROOT / "tests").glob("*.py"):
            cases = [node.name for node in ast.walk(ast.parse(path.read_text()))
                     if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
                     if any(ast.unparse(d).split("(")[0] == "cocotb.test"
                            for d in node.decorator_list)]
            if cases:
                self.assertTrue(path.stem.startswith("test_"), path)
                found[path.stem[5:]] = sorted(cases)
        self.assertEqual(found, {k: sorted(v) for k, v in SUITES.items()})
