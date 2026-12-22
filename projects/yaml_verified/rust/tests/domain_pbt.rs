//! Regression and byte-for-byte output tests for `yaml_verified` (run via `verleank pbt` / `audit`).

use yaml_verified::write_quoted;

fn write(text: &str, column: usize, indent: usize, width: usize, allow_unicode: bool) -> String {
    let points: Vec<u32> = text.chars().map(|c| c as u32).collect();
    write_quoted(&points, column, indent, width, allow_unicode)
        .into_iter()
        .map(|c| char::from_u32(c).unwrap())
        .collect()
}

#[test]
fn short_text_stays_on_one_line() {
    assert_eq!(write("", 0, 2, 80, false), r#""""#);
    assert_eq!(write("Hello\tworld, she said \"hi\"", 6, 2, 80, false), r#""Hello\tworld, she said \"hi\"""#);
    assert_eq!(write("\0\u{7}\u{1b}\\\u{85}\u{a0}\u{2028}\u{2029}", 0, 2, 80, false), r#""\0\a\e\\\N\_\L\P""#);
}

#[test]
fn escapes_other_characters_by_number() {
    assert_eq!(write("\u{1}é€\u{1F600}", 0, 2, 80, false), r#""\x01\xE9\u20AC\U0001F600""#);
    assert_eq!(write("é€\u{1F600}\u{FEFF}", 0, 2, 80, true), "\"é€\\U0001F600\\uFEFF\"");
}

#[test]
fn breaks_long_lines_like_pyyaml() {
    assert_eq!(write("one two three", 0, 2, 3, false), "\"one\\\n  \\ two\\\n  \\ three\"");
}

#[test]
fn never_doubles_the_protecting_backslash() {
    // PyYAML writes `\\` on the second line here, which reads back as a real backslash.
    assert_eq!(write("a\n  b\tc", 20, 20, 20, false).replace(&" ".repeat(20), "|"), "\"a\\n\\\n|\\ \\\n|\\ b\\t\\\n|c\"");
}
