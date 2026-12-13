import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityModes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityLineSum

/-! Code the two parity contributions at each point of an arbitrary finite rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTable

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
open TerminalVacuumJacobiSigmaParityModes (key subst_key modeBody mode_at modes_regular columnF column column_name subst_column)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (B d L M : PTm n) (a b r s : ZT n) :=
  pairT (pairT (pairT B d) (pairT L M))
    (pairT (pairT (pairT a.pos a.neg) (pairT b.pos b.neg))
      (pairT (pairT r.pos r.neg) (pairT s.pos s.neg)))
ipra_subst params

def cell (B d L M ap an bp bn rp rn sp sn i j : PTm n) :=
  block B d ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨sp,sn⟩ ⟨i,L⟩ ⟨j,M⟩

@[simp] theorem subst_cell {m : ℕ} (σ : Fin n → PTm m)
    (B d L M ap an bp bn rp rn sp sn i j : PTm n) :
    Syn.subst σ (cell B d L M ap an bp bn rp rn sp sn i j) =
      cell (Syn.subst σ B) (Syn.subst σ d) (Syn.subst σ L) (Syn.subst σ M)
        (Syn.subst σ ap) (Syn.subst σ an) (Syn.subst σ bp) (Syn.subst σ bn)
        (Syn.subst σ rp) (Syn.subst σ rn) (Syn.subst σ sp) (Syn.subst σ sn)
        (Syn.subst σ i) (Syn.subst σ j) := by
  simp only [cell,subst_block]
  rfl

def table : PTm 2 :=
  let x := sndT (var 1)
  let p := fstT (fstT x)
  let q := sndT (fstT x)
  let a := fstT (fstT (sndT x))
  let b := sndT (fstT (sndT x))
  let r := fstT (sndT (sndT x))
  let s := sndT (sndT (sndT x))
  cell (fstT p) (sndT p) (fstT q) (sndT q) (fstT a) (sndT a) (fstT b) (sndT b)
    (fstT r) (sndT r) (fstT s) (sndT s) (var 0) (fstT (var 1))

theorem table_at (B d L M i j : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] inst2 table i (pairT j (params B d L M a b r s)) ≐
      block B d a b r s ⟨i,L⟩ ⟨j,M⟩ := by
  change Γ ⊢[PRAAx] inst2 table i (pairT j (params B d L M a b r s)) ≐
    cell B d L M a.pos a.neg b.pos b.neg r.pos r.neg s.pos s.neg i j
  simp only [inst2,table,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (cell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) : PTm 14)
    with [(by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      (by ipra_pair_simp using [params]),
      .eqRefl i, fst_pair _ _] using [subst_cell]

def sliceF := nameF blockF table
def slice (B d L M N j : PTm n) (a b r s : ZT n) := data N (pairT j (params B d L M a b r s))
ipra_subst slice [subst_params]

#print axioms table_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTable
