package lawful

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
)

const lakefile = `name = "proofs"
defaultTargets = ["LawfulGen"]

[[lean_lib]]
name = "LawfulGen"
globs = ["LawfulGen.+"]

[[lean_lib]]
name = "Proofs"
globs = ["Proofs.+"]
`

// WriteFiles writes the generated definitions into the lean directory of each
// target except dependencies, so that an editor can check handwritten proofs against them. It
// creates a Lake project there if there is none, and never touches Proofs.
// It returns the files that it wrote.
func WriteFiles(targets []*Target) ([]string, error) {
	var written []string
	write := func(path, content string) error {
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			return err
		}
		if old, err := os.ReadFile(path); err == nil && string(old) == content {
			return nil
		}
		written = append(written, path)
		return os.WriteFile(path, []byte(content), 0o644)
	}
	missing := func(path string) bool {
		_, err := os.Stat(path)
		return errors.Is(err, os.ErrNotExist)
	}
	for _, t := range targets {
		if t.Dep {
			continue // its files may be in another module
		}
		if err := write(filepath.Join(t.LeanDir, moduleFile(t.GenModule())+".lean"), t.Generate()); err != nil {
			return written, err
		}
		if path := filepath.Join(t.LeanDir, "lakefile.toml"); missing(path) {
			if err := write(path, lakefile); err != nil {
				return written, err
			}
		}
		if path := filepath.Join(t.LeanDir, "lean-toolchain"); missing(path) {
			out, err := exec.Command("lean", "--version").Output()
			m := regexp.MustCompile(`version (\d+\.\d+\.\d+[-\w]*)`).FindSubmatch(out)
			if err != nil || m == nil {
				return written, fmt.Errorf("cannot tell the Lean version: %w", err)
			}
			if err := write(path, fmt.Sprintf("leanprover/lean4:v%s\n", m[1])); err != nil {
				return written, err
			}
		}
	}
	return written, nil
}
