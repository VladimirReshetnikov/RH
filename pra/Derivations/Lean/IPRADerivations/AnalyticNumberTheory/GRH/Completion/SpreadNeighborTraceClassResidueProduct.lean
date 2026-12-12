import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassResidueColumns

/-! Multiply the two periodic tables on matching exponents,
then retain any requested principal square. In particular a
product conductor uses consecutive powers 0,…,φ(n)−1 in place
of a list of tensor basis exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborKronecker (kron subst_kron inner)
open SpreadNeighborIntegral (integral subst_integral subst_integer)
open SpreadNeighborIntegralProduct (multiply)
open SpreadNeighborResidueMatrix (entry)

def combinedBody : PTm 3 :=
  let i := var 0
  let j := var 1
  let m := fstT (sndT (var 2))
  let p := sndT (sndT (var 2))
  qmul (cell (fstT (fstT (var 2))) (rem i m) (rem j m))
    (cell (sndT (fstT (var 2))) (rem i p) (rem j p))

def combined (C D m p t : PTm n) := table combinedBody t t (pairT (pairT C D) (pairT m p))

def paired (X Y a b m p t : PTm n) := pick (kron X Y a b m p) (b*a) m p t

ipra_subst combined [subst_table]
ipra_subst paired [subst_pick,subst_kron]

theorem combined_at (C D m p : PTm n) (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (combined C D m p t) i j ≐
      qmul (cell C (rem i m) (rem j m)) (cell D (rem i p) (rem j p)) := by
  refine (table_lookup combinedBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [combinedBody,subst_qmul,subst_cell]

theorem combined_integral {C D : PTm n} (t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le one p)
    (u : Γ ⊢[PRAAx] integral C m) (v : Γ ⊢[PRAAx] integral D p) :
    Γ ⊢[PRAAx] integral (combined C D m p t) t := by
  ipra_enter [hi,hj] with [u,v,hm,hp] using [subst_integral,subst_combined,subst_cell,subst_integer]
  ipra_rw [combined_at _ _ _ _ hi hj] using [subst_integer]
  exact multiply (entry u (inner _ hm) (inner _ hm)) (entry v (inner _ hp) (inner _ hp))

theorem paired_at (X Y a b : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (gram (paired X Y a b m p t) (b*a) t) i j ≐
      qmul (cell (gram X a m) (rem i m) (rem j m))
        (cell (gram Y b p) (rem i p) (rem j p)) := by
  refine (pick_gram _ _ hm hp hi hj).eqTrans ((SpreadNeighborKronecker.gram_at _ _ _ _ hp
    (address_lt i hm hp) (address_lt j hm hp)).eqTrans ?_)
  have u := address_at m i hp
  have v := address_at m j hp
  ipra_rw [u.andE₁,v.andE₁,u.andE₂,v.andE₂] using [subst_qmul,subst_cell]

theorem combined_gram {C D X Y : PTm n} (t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le one p)
    (u : Γ ⊢[PRAAx] same C (gram X a m) m m) (v : Γ ⊢[PRAAx] same D (gram Y b p) p p) :
    Γ ⊢[PRAAx] same (combined C D m p t) (gram (paired X Y a b m p t) (b*a) t) t t := by
  ipra_enter [hi,hj] with [u,v,hm,hp] using [subst_same,subst_combined,subst_paired,subst_cell,subst_gram]
  exact (combined_at _ _ _ _ hi hj).eqTrans
    ((qmul_congr (SpreadMatrixTrace.read u (inner _ hm) (inner _ hm))
      (SpreadMatrixTrace.read v (inner _ hp) (inner _ hp))).eqTrans
        (paired_at _ _ _ _ hm hp hi hj).eqSymm)

#print axioms combined_integral
#print axioms combined_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
