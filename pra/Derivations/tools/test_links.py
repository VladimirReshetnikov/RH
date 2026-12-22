"""Regression tests for module catalog totals."""
import unittest

if __package__:
    from .links import update_catalog_count
else:
    from links import update_catalog_count


class CatalogCounts(unittest.TestCase):
    table = """
| Module | Packet | Theorems |
|---|---|---|
| [`A/X`](X.lean) | [`A/Y`](Y.lean) | See [also](Z.lean). |
| [`A/W`](W.lean) | | |
"""

    def test_counts_only_distinct_modules_in_first_column(self):
        for title in ("Catalog of", "This catalog lists", "This catalog covers"):
            with self.subTest(title=title):
                rows = self.table + "| [`A/X`](X.lean) | | |\n"
                before = f"{title} 1,002 modules." + rows
                expected = f"{title} 2 modules." + rows
                self.assertEqual(update_catalog_count(before), expected)
                self.assertEqual(update_catalog_count(expected), expected)

    def test_preserves_unrelated_text(self):
        for text in ("This catalog lists 10 modules.", "Selected modules." + self.table,
                     self.table + "Catalog of 80 modules"):
            self.assertEqual(update_catalog_count(text), text)


if __name__ == "__main__":
    unittest.main()
