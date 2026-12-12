import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMeanRestriction

/-! Restrict a character before averaging over conjugates. The
two conjugation tables act on different index sets but use the
same list of conjugating elements. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRestriction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (column)
open SpreadClassPairing (average average_at meanEnergy orbit orbit_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionAt (p q f : PTm 2) (J i t u z a : PTm n) :=
  let r := inst2 p i (pairT a t)
  lt r J ⋏ inst2 f r z ≐ inst2 q (inst2 f i z) (pairT a u)

def conjugates (p q f : PTm 2) (J G i t u z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    actionAt p q f (Syn.shift J) (Syn.shift i) (Syn.shift t) (Syn.shift u) (Syn.shift z) (var 0))

def intertwines (p q f : PTm 2) (J G t u z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift J) ⟶
    conjugates p q f (Syn.shift J) (Syn.shift G) (var 0) (Syn.shift t) (Syn.shift u) (Syn.shift z))

ipra_subst actionAt
ipra_subst conjugates [Syn.subst_shift,Syn.shift_subst]
ipra_subst intertwines [Syn.subst_shift,Syn.shift_subst]

theorem conjugate_column (X Y p q f : PTm 2) (J G i x y u v z : PTm n)
    (raw : Γ ⊢[PRAAx] agrees X Y f J y v z)
    (h : Γ ⊢[PRAAx] conjugates p q f J G i (pairT x y) (pairT u v) z) :
    Γ ⊢[PRAAx] column (orbit X p) i G (pairT x y) ≐
      column (orbit Y q) (inst2 f i z) G (pairT u v) := by
  unfold column
  ipra_qsum_congr [ha] with [raw] using [subst_agrees]
  have a := h.allOpen.wk.impE ha
  simp only [Syn.shift,subst_pairT] at a
  ipra_scope j sh Δ shifting [i,x,y,u,v,z]
  have l := orbit_at (Γ := Δ) X p j i' x' y'
  have r := orbit_at (Γ := Δ) Y q j (inst2 f i' z') u' v'
  exact l.eqTrans ((agrees_at _ _ _ _ _ _ _ _ raw a.andE₁).eqTrans
    ((congrInst2 Y a.andE₂ (.eqRefl _)).eqTrans r.eqSymm))

theorem mean_agrees (X Y p q f : PTm 2) (J G x y u v z : PTm n)
    (raw : Γ ⊢[PRAAx] agrees X Y f J y v z)
    (h : Γ ⊢[PRAAx] intertwines p q f J G (pairT x y) (pairT u v) z) :
    Γ ⊢[PRAAx] agrees (average X p) (average Y q) f J
      (pairT G (pairT x y)) (pairT G (pairT u v)) z := by
  unfold agrees
  ipra_enter [hi] with [raw] using [subst_agrees]
  have a := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_pairT] at a
  exact (average_at X p _ _ _).eqTrans ((qmul_congr (.eqRefl _)
    (conjugate_column _ _ _ _ _ _ _ _ _ _ _ _ _ raw a)).eqTrans (average_at Y q _ _ _).eqSymm)

theorem of_character (X Y p q f g : PTm 2) (J M G x y u v z : PTm n)
    (h : Γ ⊢[PRAAx] inclusion f g J M z)
    (raw : Γ ⊢[PRAAx] agrees X Y f J y v z)
    (compat : Γ ⊢[PRAAx] intertwines p q f J G (pairT x y) (pairT u v) z)
    (total : Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy Y q M G u v))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy X p J G x y)) :=
  restrict_mean X Y p q f g J M G x y u v z h
    (mean_agrees X Y p q f J G x y u v z raw compat) total

#print axioms of_character

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRestriction
