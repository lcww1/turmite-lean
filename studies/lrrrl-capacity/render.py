"""Rebuild the standalone browser note with Python Markdown 3.8.2."""

from pathlib import Path
from markdown import markdown


def witness(n, early):
    if n < 2:
        start, loop, end = ("02", "0000113000000")[n], "", ""
    elif early:
        start, loop, end = "112220003110122", "311012", "1303"
    else:
        start, loop, end = "300021000222", "00123123", "23"
    middle = loop * max(0, n - 2)
    entries = start + middle + end
    visits = [0] * 4
    edges = [0] * 4
    words = [""] * 4
    groups = 0
    for digit in entries:
        i = int(digit)
        inside = False
        for j in range(5):
            visits[i] += 1
            if visits[i] % 5 == 0:
                words[i] += str(int(inside))
            if visits[i] % 5 in (0, 1):
                inside = not inside
            if not inside:
                break
            if j == 0:
                groups += 1
            edges[i] += 1
            i = (i + 1) % 4
        else:
            raise ValueError("unfinished run")
    x, y = groups - edges[0], groups - edges[2]
    assert all(v % 5 == 1 for v in visits)
    assert groups == 2 + sum(v // 5 for v in visits)
    assert sum((words[i][:-1] if early else words[i]).count("1") for i in (0, 2)) == n
    assert x + y == (2 if n == 0 else 6 if n == 1 else 2 * n + (6 if early else 4))

    def show(w):
        if not w:
            return "∅"
        return w[:-1] + "<del>" + w[-1] + "</del>" if early else w

    def nums(t):
        return ", ".join(map(str, t))

    return f'''<article class="{"early" if early else "all"} n{n}">
    <div class="cost">Minimum M <strong>{x} + {y} = {x + y}</strong></div>
    <p>Visits ({nums(visits)})<br>Edge uses ({nums(edges)})<br>Runs using an edge &nbsp; {groups}</p>
    <div class="arr">Corner 0 &nbsp;<code>{show(words[0])}</code><br>Corner 2 &nbsp;<code>{show(words[2])}</code></div>
    <p>External entries in order</p><div class="sequence">{start}<mark>{middle}</mark>{end}</div></article>'''


def render():
    for n in range(101):
        for b in (True, False):
            witness(n, b)
    print("202 independent witness checks passed")
    style = (
        Path("style.css").read_text()
        + """
h2{padding-top:20px;border-top:1px solid #b4c9c6}
.demo{margin:26px 0;background:#e4f3ea;font:15px/1.5 system-ui,sans-serif;padding:19px;border-radius:12px}
.demo h3{margin:0 0 14px}.demo p{margin:.65em 0}
.demo input{position:absolute;opacity:0;width:1px;height:1px}
.demo label{display:inline-block;margin:0 4px 6px 0;padding:4px 9px;cursor:pointer;background:white;border:1px solid #aac6ba;border-radius:5px}
.demo input:checked+label{color:white;background:#106354}
.demo input:focus-visible+label{outline:3px solid #c3772e}
.demo article{display:none;background:#fffefa;padding:14px 16px;margin-top:8px;border-radius:7px}
.cost{font-weight:600;font-size:19px}.cost strong{margin-left:12px}
.sequence,.arr code{font:16px/1.55 ui-monospace,monospace;letter-spacing:.06em;overflow-wrap:anywhere}
.sequence mark{background:#fbe0c6;color:#7b2d0e}.arr del{color:#ae4937;text-decoration-thickness:2px}
@media print{.demo{display:none}}"""
    )
    demo = '<div class="demo"><h3>Inspect a history attaining the minimum</h3>'
    for k, name in [("all", "All hits H"), ("early", "Earlier hits B")]:
        demo += f'<input type="radio" name="mode" id="{k}" {"checked" if k == "early" else ""}><label for="{k}">{name}</label>'
    demo += "<p>Required number of hits</p>"
    for n in range(13):
        demo += f'<input type="radio" name="number" id="n{n}" {"checked" if n == 4 else ""}><label for="n{n}">{n}</label>'
        for key in ("all", "early"):
            style += f"# {key}:checked ~ #n{n}:checked ~ .{key}.n{n}{{display:block}}".replace(
                "# ", "#"
            )
    demo += "".join(witness(n, early) for n in range(13) for early in (False, True))
    demo += "<p>Read the bits from left to right, starting at visit 5. A 1 means internal arrival. A struck digit is omitted from B. The shaded digits form the repeated part of the entry list.</p></div>"
    page = markdown(
        Path("README.md").read_text(), extensions=["tables", "fenced_code", "toc"]
    )
    assert page.count("<!--demo-->") == 1
    page = (
        page.replace("<!--demo-->", demo)
        .replace("<table>", '<div class="scroll"><table>')
        .replace("</table>", "</table></div>")
    )
    Path("Capacity.html").write_text(
        '<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>Shared-corner capacities</title><style>'
        + style
        + "</style><main><header>SHIFTED ANTS &nbsp; / &nbsp; A LOCAL CAPACITY THEOREM</header>"
        + page
        + "</main></html>"
    )


if __name__ == "__main__":
    render()
