# Draft: Bug Report for PyYAML

Not submitted yet. Paste everything below the line into a new issue at <https://github.com/yaml/pyyaml/issues>, after
rewriting it in your own words. Background: [yaml_case_study.md](yaml_case_study.md).

---

**Title:** `safe_dump` adds a backslash to a string when a double-quoted scalar is folded twice at the same space

The pure Python emitter can write a double-quoted string that loads back as a different string. There is no error.

```python
import yaml

data = {"a": {"b": {"c": "x\t y"}}}
text = yaml.safe_dump(data, width=5)
print(text)
print(yaml.safe_load(text))
```

Output:

```text
a:
  b:
    c: "x\t\
      \\
      \ y"

{'a': {'b': {'c': 'x\t\\  y'}}}
```

Expected: `{'a': {'b': {'c': 'x\t y'}}}`. The loaded string has an extra backslash and an extra space.

`width=5` only keeps the example short. With default settings the same string breaks at 40 levels of nesting, with
`indent=4` at 20 levels, and with `indent=8` at 11.

**Versions:** PyYAML 6.0.5 and `main` (a93e028), Python 3.13.5. `CSafeDumper` is not affected.

**Cause:** in `Emitter.write_double_quoted`, when the text after a fold starts with a space, the emitter writes a
backslash to protect that space. If the indentation alone already reaches `best_width`, the next pass of the loop folds
again before the space is written. The protecting backslash and the backslash of the new fold then form `\\`, which is
an escaped backslash.

**Possible fix:** do not fold between the protecting backslash and its space.

```diff
     def write_double_quoted(self, text, split=True):
         self.write_indicator('"', True)
         start = end = 0
+        protected = -1      # index of a space that already has its backslash
         while end <= len(text):
@@
             if 0 < end < len(text)-1 and (ch == ' ' or start >= end)    \
-                    and self.column+(end-start) > self.best_width and split:
+                    and self.column+(end-start) > self.best_width and split \
+                    and end != protected:
@@
                 if text[start] == ' ':
+                    protected = start
                     data = '\\'
```

I compared the emitter with and without this change on 727,348 random strings. With the change, every string loaded back
unchanged, and the output was the same wherever the current output is correct. The pure Python
tests pass (1,307; I did not build the libyaml extension).
