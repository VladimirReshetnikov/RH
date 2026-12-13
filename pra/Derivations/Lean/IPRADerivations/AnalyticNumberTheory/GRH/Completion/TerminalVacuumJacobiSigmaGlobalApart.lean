import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaGlobalZeros

/-! A uniform arithmetic height decides sigma apartness on every signed mesh and computes a reciprocal at every nonlattice point. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open TerminalVacuumJacobiSigmaDoubleClock (times)
open TerminalVacuumJacobiSigmaBandSelection (exponent)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaDyadicTest (lattice zero_at)
open TerminalVacuumJacobiSigmaDyadicSelect (preserve)
open TerminalVacuumJacobiSigmaDoubleDescent (descend)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaZeroSeparation (excludes_zero)
open TerminalVacuumJacobiSigmaDoubleHeight (later)
open GaussianNameReciprocal (apart nameData nameF name_fast product_one)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameRingLaws (oneF)
open GaussianNameEquivalence (crossEquivalent)
open GaussianEuclideanDistanceName (pointCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def horizontalHeight (B d H : PTm n) (a b : ZT n) :=
  let i := exponent (two*B) a
  let k := TerminalVacuumJacobiSigmaHalfVertical.height B d H (times i a) (times i b)
  TerminalVacuumJacobiSigmaDoubleDescent.height B d H i k a b

theorem horizontal (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hb : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero)
    (ha : Γ ⊢[PRAAx] le one (remainder a (two*B))) :
    Γ ⊢[PRAAx] apart sigmaF (horizontalHeight B d H a b) (sigma B d H a b) := by
  let N := two*B
  let i := exponent N a
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hm := TerminalVacuumJacobiSigmaBandSelection.hit N a hN ha
  exact descend B d H i _ a b hB hd (TerminalVacuumJacobiSigmaHorizontalExcludes.middle
    B d H (times i a) (times i b) hB hd (preserve N i b hN hb) hm)

def height (B d H : PTm n) (a b : ZT n) :=
  GaussianNamedProductApartness.height
    (TerminalVacuumJacobiSigmaVerticalRows.height B d H a b) (horizontalHeight B d H a b)

def certified (B d H : PTm n) (a b : ZT n) :=
  apart sigmaF (height B d H a b) (sigma B d H a b)

theorem decide (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] lattice B a b ⋎ certified B d H a b := by
  have hf := sigma_name B d H a b hB hd
  refine .orE (lt_or_le zero (remainder b (two*B))) ?_ ?_
  · exact .orI₂ (later sigmaF _ _ _ hf.wk (TerminalVacuumJacobiSigmaVerticalRows.reciprocal
      B d H a b hB.wk hd.wk Prf.hyp0) (le_add_right _ _))
  · have e : le (remainder b (two*B)) zero :: Γ ⊢[PRAAx] remainder b (two*B) ≐ zero :=
      le_antisymm Prf.hyp0 (zero_le _)
    refine .orE (lt_or_le zero (remainder a (two*B))) ?_ ?_
    · exact .orI₂ (later sigmaF _ _ _ hf.wk.wk
        (horizontal B d H a b hB.wk.wk hd.wk.wk e.wk Prf.hyp0) (le_add_left _ _))
    · exact .orI₁ (.andI (le_antisymm Prf.hyp0 (zero_le _)) e.wk)

theorem certify (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) (hn : Γ ⊢[PRAAx] neg (lattice B a b)) :
    Γ ⊢[PRAAx] certified B d H a b :=
  .orE (decide B d H a b hB hd) (.botE _ (hn.wk.impE Prf.hyp0)) Prf.hyp0

def inverse (B d H : PTm n) (a b : ZT n) :=
  nameData (height B d H a b) (sigma B d H a b)

def law (B d H : PTm n) (a b : ZT n) :=
  let S := sigma B d H a b
  let I := inverse B d H a b
  (le one B ⋏ le (num 5) d) ⟶
    Fm.iff (certified B d H a b) (neg (lattice B a b)) ⋏
    Fm.iff (vanishes B d H a b) (neg (certified B d H a b)) ⋏
    (neg (lattice B a b) ⟶ pointCN (nameF sigmaF) I ⋏
      crossEquivalent (multiplyF sigmaF (nameF sigmaF)) oneF (multiplyData sigmaF (nameF sigmaF) S I) S)

theorem result (B d H : PTm n) (a b : ZT n) : Γ ⊢[PRAAx] law B d H a b := by
  let Δ := (le one B ⋏ le (num 5) d) :: Γ
  have h : Δ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  have hf := sigma_name B d H a b h.andE₁ h.andE₂
  have g := decide B d H a b h.andE₁ h.andE₂
  have c : Δ ⊢[PRAAx] neg (lattice B a b) ⟶ certified B d H a b :=
    .impI (certify B d H a b h.andE₁.wk h.andE₂.wk Prf.hyp0)
  refine .impI (.andI (.andI (.impI (.impI ?_)) c)
    (.andI (.andI (.impI (.impI ?_)) (.impI (.orE g.wk ?_ ?_))) (.impI ?_)))
  · exact (excludes_zero _ _ _ zero hf.wk.wk Prf.hyp1).impE
      (zero_at B d H a b h.andE₁.wk.wk h.andE₂.wk.wk Prf.hyp0)
  · exact (excludes_zero _ _ _ zero hf.wk.wk Prf.hyp0).impE Prf.hyp1
  · exact zero_at B d H a b h.andE₁.wk.wk h.andE₂.wk.wk Prf.hyp0
  · exact .botE _ (Prf.hyp1.impE Prf.hyp0)
  · have hi : neg (lattice B a b) :: Δ ⊢[PRAAx] certified B d H a b := c.wk.impE Prf.hyp0
    exact .andI (name_fast _ _ _ hf.wk hi) (product_one _ _ _ hf.wk hi)

theorem reciprocal_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (law (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩) :=
  closeUniv 7 (result _ _ _ _ _)

#print axioms horizontal
#print axioms decide
#print axioms certify
#print axioms result
#print axioms reciprocal_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaGlobalApart
