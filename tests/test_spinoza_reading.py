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

    def test_cartesian_parts_and_appendix(self):
        page = (STUDIES / "spinoza-cartesian-reading.md").read_text(encoding="utf8")
        main, appendix = page.split("## 附录《形而上学思想》")
        for section, sizes in [(main, (21, 37, 2)), (appendix, (6, 12))]:
            found = []
            for part, lo, hi in re.findall(r"(?m)^\| (I+)\.(\d+)(?:–(\d+))? \|", section):
                self.assertLessEqual(int(lo), int(hi or lo))
                found.extend((part, n) for n in range(int(lo), int(hi or lo) + 1))
            self.assertEqual(found, [(p, n) for p, last in zip(CHAPTERS, sizes)
                                     for n in range(1, last + 1)])

    def test_short_treatise_dialogues_and_appendices(self):
        page = (STUDIES / "spinoza-short-reading.md").read_text(encoding="utf8")
        positions = re.findall(r"(?m)^\| ([^|]+) \| \[\d+\]\(", page)
        self.assertEqual(positions, [
            "I.1", "I.2", "对话一", "对话二", *(f"I.{n}" for n in range(3, 11)), "II 序",
            *(f"II.{n}" for n in range(1, 27)), "附录一", "附录二"])

    def test_grammar_and_annotations(self):
        grammar = (STUDIES / "spinoza-grammar-reading.md").read_text(encoding="utf8")
        self.check_ranges(grammar, 33)
        starts = re.findall(r"(?m)^\| \d+ \| \[(\d+)\]\(https://www\.iliesi\.cnr\.it/"
                            r"spinoza/SpiCGLH/SpiCGLH(\d+)\.jpg\)", grammar)
        self.assertEqual(len(starts), 33)
        for label, scan in starts:
            self.assertEqual(label, scan)
            self.assertIn(int(scan), range(1, 113))
        notes = (STUDIES / "spinoza-notes-reading.md").read_text(encoding="utf8")
        self.check_ranges(notes, 39)

    def test_surviving_and_inferred_correspondence(self):
        page = (STUDIES / "spinoza-letters.md").read_text(encoding="utf8")
        extant, missing = page.split("## 缺文另记")
        rows = [line.split("|")[1:-1] for line in extant.splitlines() if line.startswith("| [")]
        labels = [str(n) for n in range(1, 85)]
        labels[29] = "30A/B"
        for n, extra in [(67, ["67A"]), (48, ["48A", "48B"]), (12, ["12A"])]:
            labels[n:n] = extra
        # The Spinoza Web record numbers are distinct from editorial letter numbers.
        ids = [
            6, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 22, 26, 28, 32, 31,
            33, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 51, 52, 53,
            54, 55, 58, 61, 63, 64, 65, 67, 70, 72, 73, 75, 76, 77, 81, 82,
            83, 84, 85, 91, 93, 94, 95, 96, 97, 98, 99, 100, 103, 105, 106, 109,
            111, 114, 115, 117, 118, 120, 78, 121, 123, 124, 125, 126, 127, 128, 130, 129,
            131, 132, 133, 136, 137, 138, 139, 141,
        ]
        self.assertEqual(len(ids), len(labels))
        self.assertEqual([row[0].strip() for row in rows],
                         [f"[{n}](https://spinozaweb.org/letters/{i})" for n, i in zip(labels, ids)])
        for label, (_, party, pages, topic, question) in zip(labels, rows):
            with self.subTest(letter=label):
                self.assertTrue(party.strip() and topic.strip() and question.strip())
                self.assertEqual(pages.count("#page="), 2 if label == "30A/B" else 1)
        directions = [row[1].split("·")[-1].strip() for row in rows]
        self.assertEqual(directions.count("发"), 50)
        self.assertEqual(directions.count("来") + directions.count("转"), 37)
        self.assertEqual(directions[labels.index("42")], "第三人")
        self.assertIn("署名有异", rows[labels.index("80")][1])
        inferred = []
        for count, links in re.findall(r"(?m)^\| [^|]+ \| (\d+) \| (.+) \|$", missing):
            group = re.findall(r"\[(\d+)\]\(https://spinozaweb\.org/letters/\1\)", links)
            self.assertEqual(len(group), int(count))
            inferred.extend(map(int, group))
        self.assertEqual(sorted(inferred), [
            14, 18, 20, 25, 27, 29, 30, 34, 37, 42, 47, 50, 56, 57, 59, 60,
            62, 66, 68, 69, 71, 74, 79, 80, 86, 87, 88, 89, 90, 92, 101, 102,
            104, 107, 108, 110, 112, 113, 116, 119, 122, 134, 135, 140, 142,
        ])
        self.assertEqual(len(set(ids + inferred)), 133)

    def test_shirley_page_references(self):
        for page in STUDIES.glob("spinoza*.md"):
            for book, pdf in re.findall(r"\[(\d+)\]\(https://homepages\.uc\.edu/[^)]+"
                                        r"Complete%20Works%20%282002%29\.pdf#page=(\d+)\)",
                                        page.read_text(encoding="utf8")):
                with self.subTest(page=page.name, print_page=book):
                    self.assertEqual(int(book) + 22, int(pdf))

    def test_local_reading_links(self):
        tasks = (ROOT / "TASKS.md").read_text(encoding="utf8")
        pages = [*STUDIES.glob("spinoza*reading.md"), STUDIES / "spinoza-corpus.md",
                 STUDIES / "spinoza-letters.md"]
        for n in range(12, 28):
            study = STUDIES / f"spinoza-s{n}.md"
            self.assertIn(f"](studies/{study.name})", tasks)
            pages.append(study)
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
