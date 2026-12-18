import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialSystemDot

/-! # Read a constant identity matrix from coefficient blocks -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalPolynomialSystem

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SumFlatten (decode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalLinearProduct (padded_inside)
open GaussianRationalMonicReduction (constant)
open GaussianRationalMonicReconstruction (constant_padded constant_congr spike_hit spike_miss)
open RationalGaussianEmbedding (embed embed_congr embed_one embed_zero)
open RationalMatrixAlgebra (identityMat identityMat_diag identityMat_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a i j k m : PTm n}

private theorem decode_last (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (e : Γ ⊢[PRAAx] last a m ≐ j*m+i) :
    Γ ⊢[PRAAx] a ≐ j ⋏ i ≐ pred m := by
  have pos := Common.pos_of_one_le hm
  have hp : Γ ⊢[PRAAx] lt (pred m) m := le_congr (.eqRefl _) pos.eqSymm (le_refl _)
  have x := decode (A := a) pos hp
  have y := decode (A := j) pos hi
  exact .andI (x.andE₁.eqSymm.eqTrans ((congrAp2 quoF e (.eqRefl _)).eqTrans y.andE₁))
    (y.andE₂.eqSymm.eqTrans ((congrAp2 remF e.eqSymm (.eqRefl _)).eqTrans x.andE₂))

theorem identity_cell (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : Γ ⊢[PRAAx] lt a k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] embed (cell (identityMat (k*m)) (last a m) (j*m+i)) ≐
      entry (constant (delta a j) m) i := by
  have h := Common.pos_of_one_le hm
  have e := (padded_inside (constant (delta a j) (succ (pred m))) _ _ (le_congr (.eqRefl _) h hi)).eqSymm.eqTrans (constant_padded _ _ _)
  have c := (Foundations.SequenceComposition.entry_congr (constant_congr (.eqRefl (delta a j)) h)
    (.eqRefl i)).eqTrans e
  have x := last_lt hm ha
  have y := index_lt hj hi
  ipra_by_cases q : last a m ≐ j*m+i with *
  · have v := decode_last hm hi q
    exact (embed_congr (identityMat_diag _ _ _ x y q)).eqTrans
      (embed_one.eqTrans ((c.eqTrans ((spike_hit _ _ _ v.andE₂).eqTrans
        (delta_equal _ _ v.andE₁))).eqSymm))
  · refine (embed_congr (identityMat_off _ _ _ x y q)).eqTrans (embed_zero.eqTrans (Prf.eqSymm ?_))
    refine c.eqTrans ?_
    ipra_by_cases u : i ≐ pred m with *
    · refine (spike_hit _ _ _ u).eqTrans (delta_unequal _ _ ?_)
      ipra_enter [v] with [q,u]
      exact q.impE (congrAdd (congrMul v (.eqRefl _)) u.eqSymm)
    · exact spike_miss _ _ _ u

#print axioms identity_cell

end LeanProofs.IPRA.Analysis.RationalPolynomialSystem
