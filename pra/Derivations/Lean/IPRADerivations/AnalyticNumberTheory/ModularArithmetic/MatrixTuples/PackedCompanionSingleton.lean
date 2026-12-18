import IPRADerivations.Foundations.BoundedSingleton
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomSupport

/-! # Searching for the unique companion with specified primary support -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BoundedReflection (wit one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M N d A B C : PTm n}

private def supportTest : PTm 2 :=
  let x := fstT (var 1)
  let p := fstT (fstT x)
  let M := sndT (fstT x)
  let N := fstT (sndT x)
  let d := sndT (sndT x)
  eqb (pairT (companionTest p N (var 0)) (homSupport p M N d (var 0) (sndT (var 1)))) (pairT one one)

def supportedCompanion (p M N d A C : PTm n) :=
  lt A (size p N N) ⋏ companion p N A ⋏ homSupport p M N d A C ≐ one

def singleCompanion (p M N d C : PTm n) :=
  BoundedSingleton.single supportTest (size p N N) (dims p M N d C)

def chosenCompanion (p M N d C : PTm n) :=
  wit supportTest (size p N N) (dims p M N d C)

ipra_subst supportedCompanion [subst_size,subst_companion,subst_homSupport]
ipra_subst singleCompanion [BoundedSingleton.subst_single,subst_size,subst_dims]
ipra_subst chosenCompanion [wit,Search.mu,subst_size,subst_dims]

private theorem supportTest_at (p M N d A C : PTm n) :
    Γ ⊢[PRAAx] inst2 supportTest A (dims p M N d C) ≐
      eqb (pairT (companionTest p N A) (homSupport p M N d A C)) (pairT one one) := by
  ipra_eval [supportTest,dims,subst_companionTest,subst_homSupport]

private theorem accept (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] supportedCompanion p M N d A C) :
    Γ ⊢[PRAAx] neg (inst2 supportTest A (dims p M N d C) ≐ zero) := by
  have e := Common.congrPairT (companionTest_intro hp hn h.andE₁ h.andE₂.andE₁) h.andE₂.andE₂
  have r := (supportTest_at _ _ _ _ _ _).eqTrans (eqb_of_eq e)
  exact .impI (one_ne_zero _ (r.wk.eqSymm.eqTrans .hyp0))

private theorem read_test (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (h : Γ ⊢[PRAAx] neg (inst2 supportTest A (dims p M N d C) ≐ zero)) :
    Γ ⊢[PRAAx] supportedCompanion p M N d A C := by
  ipra_rw [supportTest_at] at h
  have e := eq_of_eqb_ne h
  exact .andI ha (.andI (companionTest_elim hp ((fst_pair _ _).eqSymm.eqTrans e.fstE))
    ((snd_pair _ _).eqSymm.eqTrans e.sndE))

theorem chosen_supported (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] singleCompanion p M N d C) :
    Γ ⊢[PRAAx] supportedCompanion p M N d (chosenCompanion p M N d C) C := by
  have e := BoundedSingleton.hit h
  exact read_test hp e.andE₁ e.andE₂

theorem chosen_unique (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] singleCompanion p M N d C)
    (a : Γ ⊢[PRAAx] supportedCompanion p M N d A C) :
    Γ ⊢[PRAAx] A ≐ chosenCompanion p M N d C :=
  BoundedSingleton.unique h a.andE₁ (accept hp hn a)

def onlyCompanion (p M N d A C : PTm n) :=
  Fm.all (supportedCompanion (Syn.shift p) (Syn.shift M) (Syn.shift N)
    (Syn.shift d) (var 0) (Syn.shift C) ⟶ var 0 ≐ Syn.shift A)

ipra_subst onlyCompanion [Syn.shift_subst,Syn.subst_shift,subst_supportedCompanion]

theorem onlyCompanion_at (h : Γ ⊢[PRAAx] onlyCompanion p M N d A C)
    (b : Γ ⊢[PRAAx] supportedCompanion p M N d B C) : Γ ⊢[PRAAx] B ≐ A := by
  ipra_elim h at B with [b] using [onlyCompanion,subst_supportedCompanion]

theorem singleCompanion_intro (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] supportedCompanion p M N d A C)
    (h : Γ ⊢[PRAAx] onlyCompanion p M N d A C) :
    Γ ⊢[PRAAx] singleCompanion p M N d C := by
  refine BoundedSingleton.intro a.andE₁ (accept hp hn a) ?_
  unfold BoundedSingleton.onlyAt
  ipra_enter [hb,e] with [hp,h] using [subst_size,subst_dims,subst_inst2,subst_onlyCompanion]
  exact onlyCompanion_at h (read_test hp hb e)

#print axioms singleCompanion_intro
#print axioms chosen_unique
#print axioms chosen_supported

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
