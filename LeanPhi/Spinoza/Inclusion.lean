import LeanPhi.Spinoza.Obstruction

/-!
S11。读者追问。I.2 证明中的概念涉及，能否按属性表的包含来读？
三个对象用来拆开部分重合与整表包含。另把这条读法带回 I.11。
-/
namespace LeanPhi.Spinoza.Inclusion
open LeanPhi.Spinoza.E1P1 LeanPhi.Spinoza.E1P09_16
open LeanPhi.Spinoza.E1P02_08 (Shared Diff WholeProfile A5)

section
variable {X A W : Type} {r : Reading X} {has : X → A → Prop}
  {involves : X → X → Prop} {g s : X} {w : W} {live : X → W → Prop}

/-- x 的属性表包含 y 的全部属性。 -/
def covers (has : X → A → Prop) (x y : X) : Prop :=
  ∀ a, has y a → has x a

/-- 保留 I.2 证明中明说的概念互不涉及。 -/
def independent (r : Reading X) (involves : X → X → Prop) : Prop :=
  ∀ x y, Substance r x → Substance r y → x ≠ y → ¬ involves x y

/-- 额外读法。只要求从属性表完全包含到概念涉及这一方向。 -/
def transfer (r : Reading X) (has : X → A → Prop) (involves : X → X → Prop) : Prop :=
  ∀ x y, Substance r x → Substance r y → covers has x y → involves x y

/-- I.2 若解释成清单任一项有别就不可能共享属性，恰好与 H5a 等强。
    只有正向用到属性归属的稳定性。 -/
theorem secondIffWhole (stable : ∀ x a, ¬¬ has x a → has x a) :
    (∀ x y, Substance r x → Substance r y → Diff has x y → ¬ Shared has x y) ↔
    WholeProfile r has := by
  refine ⟨fun h => Obstruction.wholeFromSecond h stable, ?_⟩
  rintro whole x y sx sy ⟨a, difference⟩ shared
  have same := whole x y sx sy shared a
  exact difference.elim (fun h => h.2 (same.mp h.1)) (fun h => h.2 (same.mpr h.1))

/-- I.11 特有的额外信息是 Full。给定一个在场实体，
    不必先推出普遍的 H5a，也不必假设 g 与它已共存。 -/
theorem presentFromCoverage (hg : Substance r g) (full : Full r has g)
    (apart : independent r involves) (rule : transfer r has involves)
    (hs : Substance r s) (here : live s w) (stable : ¬¬ live g w → live g w) :
    live g w := by
  apply stable
  intro absent
  have ne : g ≠ s := fun e => absent (e.symm ▸ here)
  exact apart g s hg hs ne (rule g s hg hs (fun a => full s a hs))

/-- D6 足以让神覆盖每个实体。此时从概念独立与转移规则得到的
    是对所有实体候选的约束，连未实现者也在内。 -/
theorem profileAtFull (hg : Substance r g) (full : Full r has g)
    (apart : independent r involves) (rule : transfer r has involves)
    (stable : ∀ x a, ¬¬ has x a → has x a) : WholeProfile r has := by
  have all : ∀ x, Substance r x → ∀ a, has g a → has x a := by
    intro x hx a ha
    apply stable
    intro missing
    have ne : g ≠ x := fun e => missing (e ▸ ha)
    exact apart g x hg hx ne (rule g x hg hx (fun b => full x b hx))
  intro x y hx hy _ a
  exact ⟨fun ha => all y hy a (full x a hx ha), fun ha => all x hx a (full y a hy ha)⟩

/-- 正面对照。检验有实际在场实体的情境。 -/
theorem control :
    independent (pair True) Eq ∧ transfer (pair True) Test.owns Eq ∧
    Test.present Object.base false := by
  have apart : independent (pair True) Eq := fun _ _ _ _ ne => ne
  have rule : transfer (pair True) Test.owns Eq := fun _ _ hx hy _ => hx.1.trans hy.1.symm
  exact ⟨apart, rule, presentFromCoverage Test.baseProfile.1.1 Test.baseProfile.2
    apart rule Test.baseProfile.1.1 (.inl rfl) (fun _ => .inl rfl)⟩
end

inductive Item where
  | left | right | third
open Item

def separate : Reading Item where
  inheres := Eq
  through := Eq
  needs _ _ := False

/-- 每个对象都有专属属性。前两个对象还共享 none。 -/
def profile (x : Item) (a : Option Item) : Prop :=
  a = some x ∨ (a = none ∧ x ≠ third)

theorem isolated (x : Item) : Substance separate x := ⟨rfl, rfl, fun _ _ h => h⟩

theorem privateTag {x y : Item} (h : covers profile x y) : x = y := by
  rcases h (some y) (.inl rfl) with e | e
  · cases e
    rfl
  · exact nomatch e.1

/-- 甚至把概念涉及定义为属性表包含，仍可有彼此不涉及却共享一项
    的实体。第三个对象给出 A5 的非空前件。 -/
theorem overlapWithoutInvolvement :
    (∀ x, Substance separate x) ∧ D4 profile profile ∧
    A5 profile (covers profile) ∧ independent separate (covers profile) ∧
    transfer separate profile (covers profile) ∧
    ¬ Shared profile left third ∧ Diff profile left right ∧
    Shared profile left right ∧ ¬ covers profile left right ∧
    ¬ covers profile right left ∧ ¬ WholeProfile separate profile ∧
    ¬ ∃ g, Full separate profile g := by
  have ne : left ≠ right := fun e => nomatch e
  have alone : ¬ profile right (some left) := by
    rintro (h | h)
    · cases h
    · exact nomatch h.1
  have common : Shared profile left right :=
    ⟨none, .inr ⟨rfl, fun e => nomatch e⟩, .inr ⟨rfl, fun e => nomatch e⟩⟩
  refine ⟨isolated, fun _ _ => Iff.rfl, ?_, fun _ _ _ _ h c => h (privateTag c),
    fun _ _ _ _ h => h, ?_, ⟨some left, .inl ⟨.inl rfl, alone⟩⟩, common,
    fun h => ne (privateTag h), fun h => ne (privateTag h).symm,
    fun h => alone ((h _ _ (isolated _) (isolated _) common _).mp (.inl rfl)), ?_⟩
  · exact fun x _ apart cover => apart ⟨some x, .inl rfl, cover _ (.inl rfl)⟩
  · rintro ⟨_, h, ht⟩
    rcases ht with rfl | ht
    · rcases h with e | e
      · cases e
      · exact nomatch e.1
    · exact ht.2 rfl
  · rintro ⟨g, full⟩
    have l : g = left := privateTag (fun a => full left a (isolated _))
    have r : g = right := privateTag (fun a => full right a (isolated _))
    exact ne (l.symm.trans r)

section
open AliterPower AliterPower.Item

/-- 回到 S04 的原表。概念只涉及自身时，保留 D6、独立和 A5，
    明确失效的是从完整覆盖到概念涉及这条增补。 -/
theorem coverageWithoutInvolvement :
    let mentions := fun x y => x = y ∧ Substance reading x
    Divine reading has (fun _ => True) g ∧ Full reading has g ∧
    independent reading mentions ∧ A5 has mentions ∧
    covers has g k ∧ ¬ mentions g k ∧ ¬ transfer reading has mentions ∧
    live k true ∧ ¬ live g true := by
  obtain ⟨_, _, named, _⟩ := Obstruction.partialOverlap
  have ne : g ≠ k := fun e => nomatch e
  have cov : covers has g k := fun _ _ => trivial
  refine ⟨description.1, description.2, fun _ _ _ _ h m => h m.1, ?_, cov,
    fun h => ne h.1, fun rule => ne (rule g k description.1.1 kindOnly.1 cov).1,
    trivial, id⟩
  rintro x y apart ⟨rfl, hx⟩
  obtain ⟨a, ha⟩ := named _ hx
  exact apart ⟨a, ha, ha⟩
end

#print axioms secondIffWhole
#print axioms presentFromCoverage
#print axioms profileAtFull
#print axioms control
#print axioms isolated
#print axioms privateTag
#print axioms overlapWithoutInvolvement
#print axioms coverageWithoutInvolvement
end LeanPhi.Spinoza.Inclusion
