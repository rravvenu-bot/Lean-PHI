/-!
mozi-shangtong · 《尚同上》“上之所是必皆是之”与“上有过则规谏之”

《尚同上》天子发政于天下之百姓：
“上之所是必皆是之，上之所非必皆非之。上有过则规谏之，下有善则傍荐之。
上同而不下比者，此上之所赏而下之所誉也。”

《尚同中》作“上之所是必亦是之，上之所非必亦非之。己有善傍荐之，上有过规谏之。
尚同义其上，而毋有下比之心”，《尚同下》则说“唯能以尚同一义为政”。

本文件只检验两种读法：
R-A（同于上）：下对上的一切是非判断都认同；
R-B（同于义）：下认同的是“义”，上只是义的代言。

取一个事项，上以为是而义以为非：下同于义时必有异议（可规谏），
而按 R-A 则不能有异议。两种读法只在“上贤”时重合。
见 studies/mozi-shangtong.md。
-/

namespace LeanPhi.Mozi.Shangtong

variable {Issue : Type}

/-- “上之所是必皆是之，上之所非必皆非之”：下对上的判断完全认同。 -/
def Conform (D U : Issue → Prop) : Prop := ∀ i, D i ↔ U i

/-- 下有异议：至少有一事项，下与上的判断不同。 -/
def Dissent (D U : Issue → Prop) : Prop := ∃ i, ¬ (D i ↔ U i)

/-- “上有过”：至少有一事项，上以为是而“义”以为非。 -/
def Fault (U R : Issue → Prop) : Prop := ∃ i, U i ∧ ¬ R i

/-- 下同于义：下之是非与“义”一致。 -/
def RightConform (D R : Issue → Prop) : Prop := ∀ i, D i ↔ R i

/-- 上合于义（上贤）：上之是非与“义”一致。 -/
def Sage (U R : Issue → Prop) : Prop := ∀ i, U i ↔ R i

/-- 完全认同与异议不能同时成立。 -/
theorem conform_not_dissent (D U : Issue → Prop) (hc : Conform D U) :
    ¬ Dissent D U := by
  rintro ⟨i, h⟩
  exact h (hc i)

/-- 有异议就不能完全认同。 -/
theorem dissent_not_conform (D U : Issue → Prop) (hd : Dissent D U) :
    ¬ Conform D U := by
  intro hc
  exact conform_not_dissent D U hc hd

/-- 上有过而义以为非，下同于义，则下对上的这一判断必有异议。 -/
theorem fault_rightConform_dissent (D U R : Issue → Prop)
    (hf : Fault U R) (hr : RightConform D R) : Dissent D U := by
  rcases hf with ⟨i, hU, hR⟩
  refine ⟨i, ?_⟩
  intro h
  exact hR ((hr i).mp (h.mpr hU))

/-- 字面读法（同于上）与“上有过、下同于义而可规谏”不能同时成立。 -/
theorem fault_rightConform_not_conform (D U R : Issue → Prop)
    (hf : Fault U R) (hr : RightConform D R) : ¬ Conform D U :=
  dissent_not_conform D U (fault_rightConform_dissent D U R hf hr)

/-- 上贤时，同于义与同于上重合。 -/
theorem sage_rightConform_iff_conform (D U R : Issue → Prop)
    (hs : Sage U R) : RightConform D R ↔ Conform D U := by
  constructor
  · intro hr i
    exact (hr i).trans (hs i).symm
  · intro hc i
    exact (hc i).trans (hs i)

/-- 上有过则上非全贤：“选贤”若理解为全知全善，便与“上有过”冲突。 -/
theorem fault_not_sage (U R : Issue → Prop) (hf : Fault U R) : ¬ Sage U R := by
  rintro hs
  rcases hf with ⟨i, hU, hR⟩
  exact hR ((hs i).mp hU)

/-- 若下既同于上又同于义，则上合于义。 -/
theorem conform_rightConform_sage (D U R : Issue → Prop)
    (hc : Conform D U) (hr : RightConform D R) : Sage U R := by
  intro i
  exact (hc i).symm.trans (hr i)

/-! ### 区分情境：一个事项，上以为是、义以为非 -/

inductive Case where
  | one

def CaseU : Case → Prop
  | .one => True

def CaseR : Case → Prop
  | .one => False

def CaseD : Case → Prop
  | .one => False

/-- 情境中有过：上以为是而义以为非。 -/
theorem case_fault : Fault CaseU CaseR :=
  ⟨Case.one, trivial, fun h => h⟩

/-- 情境中下同于义（下与义都以为非）。 -/
theorem case_rightConform : RightConform CaseD CaseR := by
  intro i
  cases i
  exact Iff.rfl

/-- 情境中下与上有异议。 -/
theorem case_dissent : Dissent CaseD CaseU :=
  ⟨Case.one, fun h => h.mpr trivial⟩

/-- 情境中下并非对上完全认同。 -/
theorem case_not_conform : ¬ Conform CaseD CaseU :=
  fault_rightConform_not_conform CaseD CaseU CaseR case_fault case_rightConform

/-! ### 对照情境：上贤，则同于义与同于上重合 -/

inductive SageCase where
  | one

def SageU : SageCase → Prop
  | .one => True

def SageR : SageCase → Prop
  | .one => True

def SageD : SageCase → Prop
  | .one => True

theorem sageCase_sage : Sage SageU SageR := by
  intro i
  cases i
  exact Iff.rfl

theorem sageCase_conform : Conform SageD SageU := by
  intro i
  cases i
  exact Iff.rfl

theorem sageCase_rightConform : RightConform SageD SageR := by
  intro i
  cases i
  exact Iff.rfl

/-- 上贤模型中无过。 -/
theorem sageCase_no_fault : ¬ Fault SageU SageR := by
  rintro ⟨i, hU, hR⟩
  cases i
  exact hR trivial

#print axioms conform_not_dissent
#print axioms dissent_not_conform
#print axioms fault_rightConform_dissent
#print axioms fault_rightConform_not_conform
#print axioms sage_rightConform_iff_conform
#print axioms fault_not_sage
#print axioms conform_rightConform_sage
#print axioms case_fault
#print axioms case_rightConform
#print axioms case_dissent
#print axioms case_not_conform
#print axioms sageCase_sage
#print axioms sageCase_conform
#print axioms sageCase_rightConform
#print axioms sageCase_no_fault

/-! ### 读法 R-C：结果层服从 / 过程层辩驳

分层读法（李金博提出）：
“上之所是必皆是之，上之所非必皆非之”是对结果的规定——命令既出，下在行动上服从
（上是则行、上非则止），一国只能有一个声音；
“上有过则规谏之”是对过程的规定——命令作出的过程里，下可依“义”判断上是否有过、
决定是否规劝。两层对象不同（行动 vs 判断），故可并存。
代价：须把“是之／非之”从“判断认同”读作“奉行其令”。 -/

/-- 结果层服从：下之行动与上之命令一致（上是则行，上非则止）。 -/
def Comply (A U : Issue → Prop) : Prop := ∀ i, A i ↔ U i

/-- 结果层统一：凡服从同一命令者，行动一致（“一个国家只能有一个声音”）。 -/
theorem comply_unique (A₁ A₂ U : Issue → Prop)
    (h₁ : Comply A₁ U) (h₂ : Comply A₂ U) : ∀ i, A₁ i ↔ A₂ i := by
  intro i
  exact (h₁ i).trans (h₂ i).symm

/-- 结果层不服从：至少有一事项，行动与上之命令不同（“第二种声音”）。 -/
def NonComply (A U : Issue → Prop) : Prop := ∃ i, ¬ (A i ↔ U i)

/-- 上有过时，过程层异议与结果层服从可以并存（R-C 的核心相容性）。 -/
theorem fault_rightConform_comply_dissent (D U R A : Issue → Prop)
    (hf : Fault U R) (hr : RightConform D R) (hc : Comply A U) :
    Dissent D U ∧ Comply A U :=
  ⟨fault_rightConform_dissent D U R hf hr, hc⟩

/-! ### 区分情境：上有过、下同于义、过程有异议、结果仍服从 -/

inductive RcCase where
  | one

def RcU : RcCase → Prop
  | .one => True

def RcR : RcCase → Prop
  | .one => False

def RcD : RcCase → Prop
  | .one => False

def RcA : RcCase → Prop
  | .one => True

/-- 情境中上有过：上以为是而义以为非。 -/
theorem rcCase_fault : Fault RcU RcR :=
  ⟨RcCase.one, trivial, fun h => h⟩

/-- 情境中下同于义（判断层）。 -/
theorem rcCase_rightConform : RightConform RcD RcR := by
  intro i
  cases i
  exact Iff.rfl

/-- 情境中下在判断层与上有异议（过程可规谏）。 -/
theorem rcCase_dissent : Dissent RcD RcU :=
  ⟨RcCase.one, fun h => h.mpr trivial⟩

/-- 情境中下并非在判断层对上完全认同（R-A 不成立）。 -/
theorem rcCase_not_conform : ¬ Conform RcD RcU :=
  fault_rightConform_not_conform RcD RcU RcR rcCase_fault rcCase_rightConform

/-- 情境中下在行动层服从上之命令（结果层一个声音）。 -/
theorem rcCase_comply : Comply RcA RcU := by
  intro i
  cases i
  exact Iff.rfl

/-- 服从不等于认同：结果层服从与判断层完全同上可以分开。 -/
theorem comply_not_conform_consistent : Comply RcA RcU ∧ ¬ Conform RcD RcU :=
  ⟨rcCase_comply, rcCase_not_conform⟩

/-! ### 对照情境：判断层认同、行动层不服从（两层互不还原） -/

inductive QuietCase where
  | one

def QuietU : QuietCase → Prop
  | .one => True

def QuietD : QuietCase → Prop
  | .one => True

def QuietA : QuietCase → Prop
  | .one => False

/-- 情境中下在判断层完全同上。 -/
theorem quietCase_conform : Conform QuietD QuietU := by
  intro i
  cases i
  exact Iff.rfl

/-- 情境中下在行动层不服从：判断认同不蕴含结果服从。 -/
theorem quietCase_not_comply : ¬ Comply QuietA QuietU := by
  intro h
  exact (h QuietCase.one).mpr trivial

#print axioms comply_unique
#print axioms fault_rightConform_comply_dissent
#print axioms rcCase_fault
#print axioms rcCase_rightConform
#print axioms rcCase_dissent
#print axioms rcCase_not_conform
#print axioms rcCase_comply
#print axioms comply_not_conform_consistent
#print axioms quietCase_conform
#print axioms quietCase_not_comply

end LeanPhi.Mozi.Shangtong
