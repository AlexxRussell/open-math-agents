"""Verify the insertable cycle templates for two or three negative points."""

import json
from pathlib import Path

import z3

from check_nine_points import check


if __name__ == '__main__':
    print(f'Z3 {z3.get_version_string()}')
    cases = json.loads(Path(__file__).with_name('minor_sign_templates.json').read_text())
    assert set(cases) == {'9:2', '10:3'}
    for n, negative in ((9, 2), (10, 3)):
        check(n, negative, cases[f'{n}:{negative}'], insertable=True)
