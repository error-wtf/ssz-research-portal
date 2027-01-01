#!/usr/bin/env python3
"""Regression tests for the publishable-text secret scanner."""

from pathlib import Path
import unittest

from scripts import check_secrets


class SecretScannerTests(unittest.TestCase):
    def test_private_home_paths_are_rejected(self):
        pattern = check_secrets.PATTERNS["published private path"]
        for value in (
            "/" + "home" + "/alice/project",
            "/" + "home" + "/alice/",
            "/" + "Users" + "/alice/project",
        ):
            with self.subTest(value=value):
                self.assertIsNotNone(pattern.search(value))

    def test_home_placeholder_is_accepted(self):
        pattern = check_secrets.PATTERNS["published private path"]
        self.assertIsNone(pattern.search("${HOME}/project"))

    def test_shell_and_checksum_files_are_scanned(self):
        for name in ("verify.sh", "SHA256SUMS", "TOOLCHAIN_SHA256SUMS"):
            with self.subTest(name=name):
                self.assertTrue(check_secrets.is_text_file(Path(name)))

    def test_binary_screenshot_is_not_scanned_as_text(self):
        self.assertFalse(check_secrets.is_text_file(Path("desktop.png")))


if __name__ == "__main__":
    unittest.main()
