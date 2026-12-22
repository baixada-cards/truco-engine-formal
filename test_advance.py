import unittest
from unittest.mock import patch

import advance


class Promotion(unittest.TestCase):
    def setUp(self):
        self.commit, self.head, self.tree = ("a"*40, "b"*40, "c"*40)
        self.pr = dict(merged_at="now", merge_commit_sha=self.commit,
                       head=dict(sha=self.head),
                       base=dict(ref="main", repo=dict(full_name=advance.REPO)))
        self.job = dict(name="Engine proof", app=dict(id=15368), head_sha=self.head,
                        conclusion="success",
                        details_url=f"https://github.com/{advance.REPO}/actions/runs/123/job/456")
        self.run = dict(path=".github/workflows/verification.yml", event="pull_request",
                        head_sha=self.head, conclusion="success")

    def verify(self, tree=None):
        responses = [[self.pr], dict(tree=dict(sha=self.tree)),
                     dict(check_runs=[self.job]), self.run]
        with patch.object(advance, "api", side_effect=responses):
            advance.verify(self.commit, tree or self.tree)

    def test_approved(self):
        self.verify()

    def test_wrong_tree(self):
        with self.assertRaises(ValueError):
            self.verify(self.head)

    def test_reject_drift(self):
        for obj, key, value in [(self.pr, "merge_commit_sha", self.head),
                                (self.job, "head_sha", self.tree),
                                (self.job, "conclusion", "failure"),
                                (self.job, "app", dict(id=9)),
                                (self.run, "path", "other.yml"),
                                (self.run, "event", "push"),
                                (self.run, "head_sha", self.tree),
                                (self.run, "conclusion", "cancelled")]:
            with self.subTest(key=key), patch.dict(obj, {key: value}):
                with self.assertRaises(ValueError):
                    self.verify()
