import LeanPhi.Spinoza.RestrictedThrough

/-!
实体限制与三对象模型由 AlexJuris 提交（Lean-PHI #28）。
S01 后续。把“通过某物被构想”再限制到通过实体。
用一个非实体对象展示在当前 Reading 中 H1″ 严格弱于 H1′。
-/

namespace LeanPhi.Spinoza.RestrictedEntity

open LeanPhi.Spinoza.E1P1
open LeanPhi.Spinoza.RestrictedThrough

variable {α : Type} (r : Reading α)

/-- 只在被通过的对象本身是实体时使用 H1′。 -/
def RestrictedToSubstance : Prop :=
  ∀ x y, x ≠ y → Substance r y → r.inheres x y → r.through x y → r.needs x y

/-- 在任意 Reading 中，原有的 H1′ 足以推出 H1″。 -/
theorem restrictFromRestricted (h : Restricted r) : RestrictedToSubstance r :=
  fun x y hne _ hi ht => h x y hne hi ht

/-- 原 H1 仍然蕴含只针对实体的规则。 -/
theorem restrictToSubstance (h : ThroughRequires r) :
    RestrictedToSubstance r :=
  restrictFromRestricted r (restrictRule r h)

/-- P1 的实体前件给出 hs，D5 的局部读法给出 hm。 -/
theorem conceptFromRestrictedToSubstance (h : RestrictedToSubstance r) :
    P1 r (ConceptPrior r) := by
  intro s m hs hm
  exact ⟨h m s hm.1 hs hm.2.1 hm.2.2, hs.2.2 m hm.1⟩

/-- P1 自带实体前件，H1″ 恰好刻画概念版 P1。 -/
theorem exactRange :
    RestrictedToSubstance r ↔ P1 r (ConceptPrior r) :=
  ⟨conceptFromRestrictedToSubstance r,
    fun hp x y hne hy hi ht => (hp y x hy ⟨hne, hi, ht⟩).1⟩

/-- 若额外规定每个样态关系都指向实体，两条规则就不再分离。 -/
theorem restrictedWhenTyped
    (typed : ∀ x y, AffectionOf r x y → Substance r y)
    (h : RestrictedToSubstance r) : Restricted r :=
  fun x y hne hi ht => h x y hne (typed x y ⟨hne, hi, ht⟩) hi ht

/-- 三个对象用于区分实体、样态和非实体对象。 -/
inductive EntityObject where
  | base
  | mode
  | ghost

open EntityObject

/-- base 是实体，mode 是其样态，ghost 只用于测试限制范围。 -/
def entityReading : Reading EntityObject where
  inheres _ y := y = base ∨ y = ghost
  through _ _ := True
  needs x y := x ≠ y ∧ y = base

theorem baseIsSubstance : Substance entityReading base := by
  refine ⟨Or.inl rfl, trivial, ?_⟩
  intro x hne hneeds
  exact hne hneeds.2

theorem modeIsAffection : AffectionOf entityReading mode base := by
  exact ⟨(by intro h; cases h), Or.inl rfl, trivial⟩

theorem modeNotSubstance : ¬ Substance entityReading mode := by
  intro h
  rcases h.1 with h | h <;> cases h

theorem ghostNotSubstance : ¬ Substance entityReading ghost := by
  intro h
  have hne : base ≠ ghost := by
    intro eq
    cases eq
  have bad := h.2.2 base hne
  exact bad ⟨(by intro eq; cases eq), rfl⟩

/-- 只检查实体作被通过对象时，三对象模型满足更窄规则。 -/
theorem restrictedToEntityModel :
    RestrictedToSubstance entityReading := by
  intro x y hxy hy hi ht
  cases y with
  | base => exact ⟨hxy, rfl⟩
  | mode => exact False.elim (modeNotSubstance hy)
  | ghost => exact False.elim (ghostNotSubstance hy)

/-- 以 ghost 为目标时，H1′ 失败。 -/
theorem unrestrictedFails : ¬ Restricted entityReading := by
  intro h
  have bad := h base ghost (by intro eq; cases eq) (Or.inr rfl) trivial
  have impossible : ghost = base := bad.2
  cases impossible

/-- 更窄规则仍有实际实体、样态和 P1 前件，同时给出 H1″ 不能推出 H1′ 的见证。 -/
theorem restrictedModel :
    RestrictedToSubstance entityReading ∧
    P1 entityReading (ConceptPrior entityReading) ∧
    Substance entityReading base ∧
    AffectionOf entityReading mode base ∧
    ¬ Restricted entityReading ∧
    ¬ Substance entityReading ghost := by
  have hr : RestrictedToSubstance entityReading := restrictedToEntityModel
  exact ⟨hr, conceptFromRestrictedToSubstance entityReading hr,
    baseIsSubstance, modeIsAffection, unrestrictedFails, ghostNotSubstance⟩

#print axioms restrictFromRestricted
#print axioms restrictToSubstance
#print axioms conceptFromRestrictedToSubstance
#print axioms exactRange
#print axioms restrictedWhenTyped
#print axioms baseIsSubstance
#print axioms modeIsAffection
#print axioms modeNotSubstance
#print axioms ghostNotSubstance
#print axioms restrictedToEntityModel
#print axioms unrestrictedFails
#print axioms restrictedModel

end LeanPhi.Spinoza.RestrictedEntity
