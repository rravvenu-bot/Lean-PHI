import LeanPhi.Spinoza.AliterPower
import LeanPhi.Spinoza.AliterReasons

/-!
S10。I.11 第一段另证。外因若位于一个存在的实体中，
先检查这个实体能否与神毫无共同之处，再检查同本性的分支。
-/
namespace LeanPhi.Spinoza.Obstruction
open LeanPhi.Spinoza.E1P1 LeanPhi.Spinoza.E1P09_16
open LeanPhi.Spinoza.E1P02_08 (Shared Diff WholeProfile A4 A5 p03)

variable {X A : Type}

section
variable {W : Type} {r : Reading X} {has : X → A → Prop}
  {expresses : A → Prop} {live : X → W → Prop} {g s : X} {w : W}

/-- 不预先把符合描述者认作某个指定的对象。 -/
def realized (r : Reading X) (has : X → A → Prop) (expresses : A → Prop)
    (live : X → W → Prop) (w : W) : Prop :=
  ∃ x, Divine r has expresses x ∧ Full r has x ∧ live x w

/-- D6 说明与 I.10 附释。无需先给出神存在的情境。 -/
theorem shares (full : Full r has g)
    (named : ∀ x, Substance r x → ∃ a, has x a) (hs : Substance r s) :
    Shared has s g := by
  obtain ⟨a, ha⟩ := named s hs
  exact ⟨a, ha, full s a hs ha⟩

/-- 只要求一个满足描述的存在者时，逐项相同已足够，无需对象同一。 -/
theorem byProfile (divine : Divine r has expresses g) (full : Full r has g)
    (hs : Substance r s) (present : live s w) (same : ∀ a, has s a ↔ has g a) :
    realized r has expresses live w := by
  obtain ⟨f, belongs, inj⟩ := divine.2.1
  exact ⟨s, ⟨hs, ⟨f, fun i => (same _).mpr (belongs i), inj⟩,
    fun a ha => divine.2.2 a ((same a).mp ha)⟩,
    fun x a hx ha => (same a).mpr (full x a hx ha), present⟩

/-- 旧 H5a 的作用。共享一项足以转移整张清单时，外因的载体本身满足 D6。 -/
theorem withWhole (divine : Divine r has expresses g) (full : Full r has g)
    (named : ∀ x, Substance r x → ∃ a, has x a) (whole : WholeProfile r has)
    (hs : Substance r s) (present : live s w) : realized r has expresses live w :=
  byProfile divine full hs present (whole s g hs divine.1 (shares full named hs))

/-- 若 I.2 的前件只要求清单有一处不同，无共同又排除共同属性，
    则在属性归属稳定时，可独立推出 H5a。 -/
theorem wholeFromSecond
    (second : ∀ x y, Substance r x → Substance r y → Diff has x y → ¬ Shared has x y)
    (stable : ∀ x a, ¬¬ has x a → has x a) : WholeProfile r has := by
  intro x y hx hy common a
  constructor
  · exact fun ha => stable y a fun hn => second x y hx hy ⟨a, .inl ⟨ha, hn⟩⟩ common
  · exact fun ha => stable x a fun hn => second x y hx hy ⟨a, .inr ⟨ha, hn⟩⟩ common

/-- 若要求指定的 g 出现，同情境版 I.5 恰好把这一步化为对象同一。
    只有从存在推同一的方向调用 I.5。 -/
theorem presentIffIdentical (unique : Fifth r has live)
    (hs : Substance r s) (hg : Substance r g)
    (present : live s w) (common : Shared has s g) : live g w ↔ s = g := by
  obtain ⟨a, ha, hb⟩ := common
  exact ⟨unique s g a w hs hg ha hb present, fun e => e ▸ present⟩

/-- 把同本性、异本性两条规则分开。这里只排除缺席时的外因。 -/
theorem noOutside {same : X → Prop} {outside : W → Prop}
    (full : Full r has g) (named : ∀ x, Substance r x → ∃ a, has x a)
    (locate : ∀ v, outside v → ∃ x, Substance r x ∧ live x v)
    (divide : ∀ x, Substance r x → same x ∨ ¬ Shared has x g)
    (concede : ∀ x v, Substance r x → live x v → same x → live g v)
    (absent : ¬ live g w) : ¬ outside w := by
  intro out
  obtain ⟨x, hx, here⟩ := locate w out
  exact (divide x hx).elim (fun h => absent (concede x w hx here h)) (fun h =>
    h (shares full named hx))

/-- 接回 S04。只在假定缺席的情境中检验外因，保留内因和稳定性条件。 -/
theorem byCases {same : X → Prop} {inside outside : W → Prop} {clash : Prop}
    (why : AliterReasons.explained (live g) inside outside)
    (internal : ∀ v, inside v → clash) (consistent : ¬ clash)
    (full : Full r has g) (named : ∀ x, Substance r x → ∃ a, has x a)
    (locate : ∀ v, outside v → ∃ x, Substance r x ∧ live x v)
    (divide : ∀ x, Substance r x → same x ∨ ¬ Shared has x g)
    (concede : ∀ x v, Substance r x → live x v → same x → live g v)
    (stable : ∀ v, ¬¬ live g v → live g v) : Necessary live g :=
  AliterReasons.byReasons (outside := fun v => ¬ live g v ∧ outside v)
    (fun v h => (why v h).imp id (fun ho => ⟨h, ho⟩)) internal consistent
    (fun _ h => noOutside full named locate divide concede h.1 h.2) stable

/-- 正面对照。有一个实际在场的载体，且对它实际调用清单转移。 -/
theorem control :
    WholeProfile (pair True) Test.owns ∧
    realized (pair True) Test.owns (fun _ => True) Test.present false := by
  have whole : WholeProfile (pair True) Test.owns :=
    fun _ _ sx sy _ _ => ⟨fun _ => sy.1, fun _ => sx.1⟩
  exact ⟨whole, withWhole Test.baseProfile.1 Test.baseProfile.2
    (fun _ hx => ⟨0, hx.1⟩) whole Test.baseProfile.1.1 (.inl rfl)⟩
end

section
open AliterPower AliterPower.Item

/-- S04 的 k 与 g 共享 0，却不共享 1。即使只问是否有某个满足 D6 的
    存在者，答案仍是否定的。I.5 只约束同时存在的实体。 -/
theorem partialOverlap :
    Divine reading has (fun _ => True) g ∧ Full reading has g ∧
    (∀ x, Substance reading x → ∃ a, has x a) ∧ Fifth reading has live ∧
    Substance reading k ∧ live k true ∧ Shared has k g ∧
    ¬ (∀ a, has k a ↔ has g a) ∧ ¬ WholeProfile reading has ∧
    ¬ realized reading has (fun _ => True) live true := by
  have common : Shared has k g := ⟨0, rfl, trivial⟩
  have different : ¬ (∀ a, has k a ↔ has g a) :=
    fun h => kindOnly.2.2.2.2.1 0 ((h 1).mpr trivial)
  refine ⟨description.1, description.2, ?_, fifth, kindOnly.1, trivial, common, different,
    fun whole => different (whole k g kindOnly.1 description.1.1 common), ?_⟩
  · intro x hx
    cases x with
    | g => exact ⟨0, trivial⟩
    | k => exact ⟨0, rfl⟩
    | m n => exact nomatch (show m n = k from hx.1)
  · rintro ⟨x, divine, full, here⟩
    have e := onlyPresentSubstance x true divine.1 here
    exact kindOnly.2.2.2.2.2 (e ▸ full)

/-- 同一张表说明，若接受上述 I.2 的较宽前件，就必须撤去这个例子。 -/
theorem failsBroadSecond :
    Diff has k g ∧ Shared has k g :=
  ⟨⟨1, .inr ⟨trivial, fun h => Nat.noConfusion (show 1 = 0 from h)⟩⟩,
   0, rfl, trivial⟩

/-- 任意划分都在同一对对象上遇到问题。不能靠改写“同本性”的定义，
    在保留此例时同时得到异者无共同、同者即承认有神。 -/
theorem noPartition (same : Item → Prop) :
    ¬ ((same k ∨ ¬ Shared has k g) ∧
      (same k → realized reading has (fun _ => True) live true)) := by
  obtain ⟨_, _, _, _, _, _, common, _, _, none⟩ := partialOverlap
  exact fun h => h.1.elim (fun h' => none (h.2 h')) (fun h' => h' common)
end

/-- 旁检。若把阻止解释为造成另一个结果 n，A4、A5 何时足以排除它？
    全称量化避免把某一张恰好没有因果边的图当作一般论证。 -/
theorem removalIff (content : X → A → Prop) (p n : X) :
    (∀ causes involves, A4 causes involves → A5 content involves →
      ∀ x, ¬ Shared content x p → ¬ causes x n) ↔
    (∀ x, ¬ Shared content x p → ¬ Shared content x n) :=
  ⟨fun h => h (Shared content) (fun y x => Shared content x y)
    (fun _ _ => id) (fun _ _ => id),
   fun h _ _ a4 a5 x apart => p03 a4 a5 (h x apart)⟩

inductive Term where
  | source | positive | negative
open Term

/-- 否定项保留肯定项的全部内容，还增加了来源的内容。 -/
def content : Term → Bool → Prop
  | source, a => a = true
  | positive, a => a = false
  | negative, _ => True

def causes (x y : Term) : Prop := x = source ∧ y = negative

theorem twoTargets :
    A4 causes (fun y x => causes x y) ∧ A5 content (fun y x => causes x y) ∧
    (∀ a, content positive a → content negative a) ∧
    ¬ Shared content source positive ∧ ¬ causes source positive ∧ causes source negative := by
  have a5 : A5 content (fun y x => causes x y) := by
    rintro _ _ apart ⟨rfl, rfl⟩
    exact apart ⟨true, rfl, trivial⟩
  have apart : ¬ Shared content source positive := by
    rintro ⟨_, ht, hf⟩
    exact Bool.noConfusion ((show _ = true from ht).symm.trans hf)
  have a4 : A4 causes (fun y x => causes x y) := fun _ _ => id
  exact ⟨a4, a5, fun _ _ => trivial, apart, p03 a4 a5 apart, rfl, rfl⟩

#print axioms shares
#print axioms byProfile
#print axioms withWhole
#print axioms wholeFromSecond
#print axioms presentIffIdentical
#print axioms noOutside
#print axioms byCases
#print axioms control
#print axioms partialOverlap
#print axioms failsBroadSecond
#print axioms noPartition
#print axioms removalIff
#print axioms twoTargets
end LeanPhi.Spinoza.Obstruction
