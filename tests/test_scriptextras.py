import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import scriptcore as sc
import scriptextras as x

E = sc.Element


def script():
    return [E(sc.SCENE, "INT. KITCHEN - DAY"), E(sc.ACTION, "Bob  walks in the the room."),
            E(sc.CHARACTER, "BOB"), E(sc.DIALOGUE, "Hello."), E(sc.CHARACTER, "BOB"), E(sc.DIALOGUE, "Hi."),
            E(sc.CHARACTER, "BOBB"), E(sc.DIALOGUE, "Typo cue."), E(sc.CHARACTER, "SARAH"),
            E(sc.ACTION, ""), E(sc.DIALOGUE, "Orphan."), E(sc.SCENE, "KITCHEN")]


def test_issues_found():
    codes = {i.code for i in x.format_issues(script(), {})}
    assert {"spaces", "repeat", "variant", "cue_no_speech", "empty", "speech_no_cue", "no_prefix"} <= codes


def test_fix_all_cleans_up():
    els = script()
    x.fix_all(els, x.format_issues(els, {}))
    assert els[1].text == "Bob walks in the room."
    assert all(sc.clean_name(e.text) != "BOBB" for e in els if e.kind == sc.CHARACTER)
    left = {i.code for i in x.format_issues(els, {})}
    assert not left & {"spaces", "repeat", "variant", "empty", "speech_no_cue"}


def test_reports_render_and_export():
    els = script()
    els[1].rev = 1
    for kind in ("dialogue", "revisions"):
        assert "BOB" in sc.report_text("dialogue", els, {}) or kind == "revisions"
        assert sc.report_blocks(kind, els, {})[2]
    assert sc.build_reports_pdf(els, {"title": "T"}, ["dialogue", "revisions"]).startswith(b"%PDF")


def test_names_and_inserts():
    assert len(x.generate_names("Irish", "Female", 8)) == 8
    assert all(n.isupper() for n in x.generate_names(count=5, upper=True))
    assert x.date_text(__import__("datetime").date(2026, 1, 5)) == "January 5, 2026"


def test_alternate_dialogue():
    d = E(sc.DIALOGUE, "One.")
    x.alt_add(d)
    d.text = "Two."
    assert x.alt_cycle(d) and d.text == "One." and d.alts == ["Two."]
    assert x.alt_cycle(d, -1) and d.text == "Two."
    back, _m = sc.from_osf(sc.to_osf([E(sc.SCENE, "INT. A - DAY"), d], {}))
    assert back[1].alts == d.alts and d.clone().alts == d.alts
    assert x.alt_drop(d) and d.text == "One." and not d.alts


def test_versions_and_story_map():
    els = script()
    sc.ensure_uids(els)
    meta = {}
    x.add_version(meta, els, "first")
    assert x.add_version(meta, els, "", True) is None
    els[3].text = "Changed."
    assert [e.text for e in x.unpack_version(meta["versions"][0])][3] == "Hello."
    for i in range(30):
        x.add_version(meta, els, "v%d" % i)
    assert len(meta["versions"]) == x.VERSION_LIMIT
    sm = x.story_map(els, {})
    acts = [m["act"] for m in sm]
    assert sm and acts == sorted(acts) and set(acts) <= {1, 2, 3}
    b = x.board(meta)
    beat = x.new_beat(b, 5, 6, "idea")
    assert x.beat_to_scene(beat)[0].synopsis == "idea"
