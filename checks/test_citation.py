"""Validate the release citation against the official CFF 1.2.0 schema."""
import hashlib
import json
from pathlib import Path
import re
import unittest
from urllib.request import urlopen
import os

import yaml
from jsonschema import Draft7Validator, FormatChecker

ROOT = Path(__file__).resolve().parents[1]
URL = "https://raw.githubusercontent.com/citation-file-format/citation-file-format/1.2.0/schema.json"
SHA256 = "0b8d22140da702d766df318dcff3a91af2f39521298dcf36d76315fd99cc169b"


class CitationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        local = os.environ.get("CFF_SCHEMA")
        if local:
            data = Path(local).read_bytes()
        else:
            with urlopen(URL, timeout=30) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != SHA256:
            raise ValueError("Unexpected CFF schema digest")
        schema = json.loads(data)
        Draft7Validator.check_schema(schema)
        cls.validator = Draft7Validator(schema, format_checker=FormatChecker())
        cls.citation = yaml.safe_load((ROOT / "CITATION.cff").read_text())

    def test_schema(self):
        self.validator.validate(self.citation)

    def test_release_version(self):
        version = json.loads((ROOT / "codemeta.json").read_text())["version"]
        self.assertEqual(self.citation["version"], version)
        lake = (ROOT / "lakefile.toml").read_text()
        self.assertRegex(lake, r'(?m)^version = "' + re.escape(version) + r'"$')
        for file in ("README.md", "RELEASE.md", "llms.txt"):
            self.assertEqual((ROOT / file).read_text().splitlines()[0], "# PDEControlLean")

    def test_invalid_format_version(self):
        self.assertFalse(self.validator.is_valid({**self.citation, "cff-version": self.citation["version"]}))

    def test_invalid_reference_type(self):
        ref = {"type": "preprint", "title": "Example", "authors": [{"name": "Example"}]}
        self.assertFalse(self.validator.is_valid({**self.citation, "references": [ref]}))

if __name__ == "__main__":
    unittest.main()
