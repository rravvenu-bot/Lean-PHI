"""Check the printed sequence of source references, not the readings themselves."""
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
STUDIES = ROOT / "studies"
CHAPTERS = "I II III IV V VI VII VIII IX X XI XII XIII XIV XV XVI XVII XVIII XIX XX".split()


class SpinozaReading(unittest.TestCase):
    def check_ranges(self, table, last):
        numbers = []
        for start, end in re.findall(r"(?m)^\| (\d+)(?:–(\d+))? \|", table):
            self.assertLessEqual(int(start), int(end or start))
            numbers.extend(range(int(start), int(end or start) + 1))
        self.assertEqual(numbers, list(range(1, last + 1)))

    def test_ethics_numbered_propositions(self):
        page = (STUDIES / "spinoza-ethics-reading.md").read_text(encoding="utf8")
        parts = re.split(r"(?m)^## 第([一二三四五])部", page)
        self.assertEqual(parts[1::2], list("一二三四五"))
        for name, table, last in zip(parts[1::2], parts[2::2], (36, 49, 59, 73, 42)):
            with self.subTest(part=name):
                self.check_ranges(table, last)

    def test_treatises_sections_and_chapters(self):
        page = (STUDIES / "spinoza-treatises-reading.md").read_text(encoding="utf8")
        _, intellect, theology, politics = re.split(r"(?m)^## \[《", page)
        self.check_ranges(intellect, 110)
        links = re.findall(
            r"(?m)^\| \[([^]]+)\]\(https://la\.wikisource\.org/w/index\.php\?"
            r"title=Tractatus_theologico-politicus/([^&]+)&oldid=\d+\) \|", theology)
        self.assertEqual(links, [("序言", "Praefatio")] + [(c, "Caput_" + c) for c in CHAPTERS])
        self.assertEqual(re.findall(r"(?m)^\| ([IVX]+) \|", politics), CHAPTERS[:11])

    def test_local_reading_links(self):
        tasks = (ROOT / "TASKS.md").read_text(encoding="utf8")
        pages = [*STUDIES.glob("spinoza*reading.md"), *STUDIES.glob("spinoza-s1[2-8].md")]
        for page in pages:
            for link in re.findall(r"\]\(([^)]+)\)", page.read_text(encoding="utf8")):
                if "://" in link or link.startswith("#"):
                    continue
                path, _, anchor = link.partition("#")
                with self.subTest(page=page.name, link=link):
                    self.assertTrue((page.parent / path).is_file())
                    if path == "../TASKS.md" and anchor:
                        self.assertIn(f'id="{anchor}"', tasks)


if __name__ == "__main__":
    unittest.main()
