#!/usr/bin/env python3
"""check_links.py accepts a fragment only for a real id or a documented hash route (fail closed)."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_links  # noqa: E402


def run(tmp, destination):
    (tmp / "a.html").write_text('<a href="b.html#green">x</a>', encoding="utf-8")
    (tmp / "b.html").write_text(destination, encoding="utf-8")
    out = io.StringIO()
    old = check_links.ROOT
    check_links.ROOT = tmp
    try:
        with contextlib.redirect_stdout(out):
            check_links.main()
        return "OK", out.getvalue()
    except SystemExit as exc:
        return "EXIT", str(exc)
    finally:
        check_links.ROOT = old


class FragmentTargetTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        self.addCleanup(self._tmp.cleanup)

    def test_real_id_is_accepted(self):
        status, message = run(self.tmp, '<div id="green"></div>')
        self.assertEqual((status, message[:2]), ("OK", "OK"))

    def test_unknown_fragment_is_rejected(self):
        status, message = run(self.tmp, "<div id=\"other\"></div>")
        self.assertEqual(status, "EXIT")
        self.assertIn("a.html: missing fragment b.html#green", message)

    def test_keys_list_with_hashchange_listener_is_accepted(self):
        destination = ("<script>const keys=['green','schur']; function route(){choose(Math.max(0,keys.indexOf(location.hash.slice(1))))} "
                       "window.addEventListener('hashchange',route);</script>")
        self.assertEqual(run(self.tmp, destination)[0], "OK")

    def test_keys_list_without_hashchange_listener_is_rejected(self):
        destination = "<script>const keys=['green']; const text='location.hash';</script>"
        self.assertEqual(run(self.tmp, destination)[0], "EXIT")

    def test_listener_without_the_fragment_in_the_keys_list_is_rejected(self):
        destination = ("<script>const keys=['schur','ppn']; function route(){choose(location.hash)} "
                       "window.addEventListener('hashchange',route);</script>")
        status, message = run(self.tmp, destination)
        self.assertEqual(status, "EXIT")
        self.assertIn("missing fragment b.html#green", message)

    def test_live_audit_page_routes_the_two_linked_fragments(self):
        audit = check_links.ROOT / "assets" / "media" / "ssz-audit.html"
        if not audit.exists():
            self.skipTest("audit page not part of this checkout")
        self.assertIn("green", check_links.hash_routes(audit))


if __name__ == "__main__":
    unittest.main()
