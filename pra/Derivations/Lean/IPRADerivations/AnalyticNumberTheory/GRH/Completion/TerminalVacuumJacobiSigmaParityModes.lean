import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityLift

/-! Centered signed mode families on finite intervals of arbitrary width. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityModes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_data_congr)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedFiniteSumFamily (nameF data regular)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityWaves (modeF)
open TerminalVacuumJacobiSigmaParityPair (frequencyTerm)
open TerminalVacuumJacobiSigmaParityBlock (block blockF section_name determinant)
open TerminalVacuumJacobiSigmaParityCodes (subst_frequencyTerm subst_block)
open TerminalVacuumJacobiSigmaParityLift (point_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def key (B d L : PTm n) (a b : ZT n) :=
  pairT (pairT B (pairT d L)) (pairT (pairT a.pos a.neg) (pairT b.pos b.neg))
ipra_subst key

def term (odd : Bool) (B d L ap an bp bn i : PTm n) :=
  frequencyTerm odd B d ⟨ap,an⟩ ⟨bp,bn⟩ ⟨i,L⟩

@[simp] theorem subst_term {m : ℕ} (σ : Fin n → PTm m) (odd : Bool) (B d L ap an bp bn i : PTm n) :
    Syn.subst σ (term odd B d L ap an bp bn i) =
      term odd (Syn.subst σ B) (Syn.subst σ d) (Syn.subst σ L) (Syn.subst σ ap)
        (Syn.subst σ an) (Syn.subst σ bp) (Syn.subst σ bn) (Syn.subst σ i) := by
  simp only [term,subst_frequencyTerm]
  rfl

def modeBody (odd : Bool) : PTm 2 :=
  let p := fstT (var 1)
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  term odd (fstT p) (fstT (sndT p)) (sndT (sndT p)) (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

theorem mode_at (odd : Bool) (B d L i : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] inst2 (modeBody odd) i (key B d L a b) ≐ frequencyTerm odd B d a b ⟨i,L⟩ := by
  change Γ ⊢[PRAAx] inst2 (modeBody odd) i (key B d L a b) ≐ term odd B d L a.pos a.neg b.pos b.neg i
  simp only [inst2,modeBody,subst_term,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (term odd (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [(by ipra_pair_simp using [key]),
      (by ipra_pair_simp using [key]),
      (by ipra_pair_simp using [key]),
      (by ipra_pair_simp using [key]),
      (by ipra_pair_simp using [key]),
      (by ipra_pair_simp using [key]),
      (by ipra_pair_simp using [key]),.eqRefl i] using [subst_term]

theorem modes_regular (odd : Bool) (B d L N : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] regularRows modeF (modeBody odd) N (key B d L a b) := by
  unfold regularRows
  ipra_enter [_hi] with [hB,hd] using [subst_key]
  exact point_congr _ (mode_at _ _ _ _ _ _ _).eqSymm (section_name _ _ _ _ _ _ hB hd)

def columnF (odd : Bool) := nameF modeF (modeBody odd)
def column (B d L N : PTm n) (a b : ZT n) := data N (key B d L a b)
ipra_subst column [subst_key]

theorem column_name (odd : Bool) (B d L N : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN (columnF odd) (column B d L N a b) :=
  regular _ _ _ _ (modes_regular odd B d L N a b hB hd)

#print axioms mode_at
#print axioms modes_regular
#print axioms column_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityModes
