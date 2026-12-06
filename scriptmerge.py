import difflib

import scriptcore as sc
import strings


def _L(key, **kw):
    text = strings.DIALOG_LABELS[key]
    return text.format(**kw) if kw else text


class Change:
    __slots__ = ("kind", "mi", "ti", "anchor", "scene", "label", "default")

    def __init__(self, kind, mi, ti, anchor, scene, label, default):
        self.kind = kind
        self.mi = mi
        self.ti = ti
        self.anchor = anchor
        self.scene = scene
        self.label = label
        self.default = default


def _sig(e):
    fmt = tuple(e.fmt) if sc.fmt_active(e.fmt, len(e.text)) else ()
    return (e.kind, e.text, fmt, e.omit, e.dual, e.align, e.note, e.synopsis, e.card, e.pbreak, e.sub, tuple(e.alts))


def _scene_names(els):
    out, cur = [], ""
    for e in els:
        if e.kind == sc.SCENE:
            cur = (e.text or "").strip() or _L("merge_untitled_scene")
        out.append(cur or _L("merge_before_first_scene"))
    return out


def _align_ids(mine, theirs):
    by_uid = {}
    for i, e in enumerate(mine):
        if e.uid and e.uid not in by_uid:
            by_uid[e.uid] = i
    pairs, used = [], set()
    for j, e in enumerate(theirs):
        i = by_uid.get(e.uid) if e.uid else None
        if i is not None and i not in used:
            pairs.append((i, j))
            used.add(i)
    return pairs


def _align_text(mine, theirs):
    a = [(e.kind, e.text) for e in mine]
    b = [(e.kind, e.text) for e in theirs]
    pairs = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if tag == "equal":
            pairs.extend(zip(range(i1, i2), range(j1, j2)))
        elif tag == "replace":
            for i, j in zip(range(i1, i2), range(j1, j2)):
                if mine[i].kind == theirs[j].kind:
                    pairs.append((i, j))
    return pairs


def _preview(e, n=60):
    t = " ".join((e.text or "").split())
    if len(t) > n:
        t = t[:n - 1] + "\u2026"
    return t or _L("merge_empty")


def compare(mine, theirs):
    pairs = _align_ids(mine, theirs)
    mode = "ids"
    if len(pairs) < 0.5 * max(1, min(len(mine), len(theirs))):
        pairs, mode = _align_text(mine, theirs), "text"
    t_to_m = {j: i for i, j in pairs}
    m_matched = set(t_to_m.values())
    m_scene, t_scene = _scene_names(mine), _scene_names(theirs)
    changes = []
    last_mi = -1
    for j, te in enumerate(theirs):
        if j in t_to_m:
            i = t_to_m[j]
            last_mi = i
            if _sig(mine[i]) != _sig(te) and te.kind != sc.IMAGE:
                what = _L("merge_changed")
                if mine[i].kind != te.kind:
                    what = _L("merge_changed_type")
                elif mine[i].text == te.text:
                    what = _L("merge_changed_fmt")
                changes.append(Change("changed", i, j, None, m_scene[i],
                                      f"{what} \u00b7 {m_scene[i]} \u00b7 {te.kind}: {_preview(te)}", True))
        elif te.kind != sc.IMAGE:
            changes.append(Change("added", None, j, last_mi, t_scene[j],
                                  f"{_L('merge_only_theirs')} \u00b7 {t_scene[j]} \u00b7 {te.kind}: {_preview(te)}", True))
    for i, me in enumerate(mine):
        if i not in m_matched and me.kind != sc.IMAGE:
            changes.append(Change("removed", i, None, None, m_scene[i],
                                  f"{_L('merge_only_yours')} \u00b7 {m_scene[i]} \u00b7 {me.kind}: {_preview(me)}"
                                  f"  {_L('merge_tick_to_delete')}", False))
    changes.sort(key=lambda c: (c.mi if c.mi is not None else c.anchor + 0.5, c.ti if c.ti is not None else -1))
    return changes, mode


def describe(e):
    if e is None:
        return _L("merge_not_in_this_copy")
    parts = [f"[{e.kind}]", e.text or _L("merge_empty")]
    if e.note:
        parts.append("\n" + _L("merge_note", v=e.note))
    if e.synopsis:
        parts.append("\n" + _L("merge_synopsis", v=e.synopsis))
    return "\n".join(parts)


def merge(mine, theirs, changes, accepted):
    replace, remove, inserts = {}, set(), {}
    for n, c in enumerate(changes):
        if n not in accepted:
            continue
        if c.kind == "changed":
            replace[c.mi] = c
        elif c.kind == "removed":
            remove.add(c.mi)
        else:
            inserts.setdefault(c.anchor, []).append(c)
    used = {e.uid for e in mine}
    out = []

    def add_theirs(c):
        e = theirs[c.ti].clone()
        if not e.uid or e.uid in used:
            e.uid = sc.new_uid()
        used.add(e.uid)
        sc.tags_set(e, [])
        out.append(e)

    for c in inserts.get(-1, []):
        add_theirs(c)
    for i, me in enumerate(mine):
        if i not in remove:
            if i in replace:
                e = theirs[replace[i].ti].clone()
                e.uid, e.snum, e.plock, e.plock_c = me.uid, me.snum or e.snum, me.plock, me.plock_c
                sc.tags_set(e, list(me.tags) if me.text == e.text else [])
                out.append(e)
            else:
                out.append(me.clone())
        for c in inserts.get(i, []):
            add_theirs(c)
    return out
