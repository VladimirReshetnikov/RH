import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborResidueSum

/-! Extend a finite row of trace tests to all integral matrix columns.
P stores signed numerators for G, while R is an unsigned row program
for the claimed residues. Only the N entries of one row are tested. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborResidueMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open SpreadNeighborNumerator (reads subst_reads)
open SpreadNeighborIntegral (integer integral subst_integer)
open SpreadNeighborDualChart (congruent subst_congruent)
open SpreadNeighborScalar (plus minus residue subst_plus subst_minus subst_residue product)
open SpreadNeighborResidueSum (forget collect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (R : PTm 2) : PTm 2 :=
  inst2 R (var 0) (fstT (var 1)) *
    residue (cell (fstT (sndT (sndT (var 1)))) (var 0) (sndT (sndT (sndT (var 1)))))
      (fstT (sndT (var 1)))

def linear (R : PTm 2) (N D z X k : PTm n) :=
  ap2 (sumF (body R)) N (pairT z (pairT D (pairT X k)))

def tests (R : PTm 2) (N D z G P t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    reads (cell (Syn.shift G) (Syn.shift t) (var 0)) (Syn.shift D)
      (fstT (cell (Syn.shift P) (Syn.shift t) (var 0))) (sndT (cell (Syn.shift P) (Syn.shift t) (var 0)))
      (inst2 R (var 0) (Syn.shift z)))

ipra_subst linear
ipra_subst tests [Syn.subst_shift,Syn.shift_subst,subst_reads,subst_cell]

theorem body_at (R : PTm 2) (D z X k j : PTm n) :
    Γ ⊢[PRAAx] inst2 (body R) j (pairT z (pairT D (pairT X k))) ≐
      inst2 R j z * residue (cell X j k) D := by
  ipra_eval [body,subst_residue,subst_cell]
  exact congrMul (congrInst2 R (.eqRefl _) (fst_pair _ _)) (.eqRefl _)

def pos : PTm 2 :=
  let a := cell (fstT (var 1)) (fstT (sndT (sndT (var 1)))) (var 0)
  let x := cell (fstT (sndT (var 1))) (var 0) (sndT (sndT (sndT (var 1))))
  fstT a*plus x + sndT a*minus x

def neg : PTm 2 :=
  let a := cell (fstT (var 1)) (fstT (sndT (sndT (var 1)))) (var 0)
  let x := cell (fstT (sndT (var 1))) (var 0) (sndT (sndT (sndT (var 1))))
  fstT a*minus x + sndT a*plus x

theorem pos_at (P X t k j : PTm n) :
    Γ ⊢[PRAAx] inst2 pos j (scalarData P X t k) ≐
      fstT (cell P t j)*plus (cell X j k) + sndT (cell P t j)*minus (cell X j k) := by
  ipra_eval [pos,scalarData,subst_plus,subst_minus,subst_cell]

theorem neg_at (P X t k j : PTm n) :
    Γ ⊢[PRAAx] inst2 neg j (scalarData P X t k) ≐
      fstT (cell P t j)*minus (cell X j k) + sndT (cell P t j)*plus (cell X j k) := by
  ipra_eval [neg,scalarData,subst_plus,subst_minus,subst_cell]

theorem entry {X N j k : PTm n} (h : Γ ⊢[PRAAx] integral X N)
    (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] integer (cell X j k) := by
  have a : Γ ⊢[PRAAx] SpreadNeighborIntegral.integralRow X N j := by
    ipra_elim h at j with [hj] using [SpreadNeighborIntegral.subst_integralRow]
  ipra_elim a at k with [hk] using [subst_integer,subst_cell]

theorem extend (R : PTm 2) (N D z G P t X k : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] tests R N D z G P t)
    (hi : Γ ⊢[PRAAx] integral X N) (ht : Γ ⊢[PRAAx] lt t N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] congruent (cell (rightMap G X N N N) t k) D (linear R N D z X k) := by
  ipra_rw [right_map_cell _ _ _ _ _ _ _ ht hk] using [subst_congruent]
  refine forget (collect scalarBody pos neg (body R) N (scalarData G X t k) (scalarData P X t k)
    (pairT z (pairT D (pairT X k))) D hd ?_)
  ipra_enter [hj] with [hd,hi,hk] using [SpreadNeighborIntegral.subst_integral,subst_scalarData,subst_reads]
  ipra_rw [scalar_body_at,pos_at,neg_at,body_at] using [subst_reads]
  exact product hd (h.allOpen.wk.impE hj) (entry hi hj hk)

#print axioms extend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborResidueMatrix
