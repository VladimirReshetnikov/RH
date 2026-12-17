import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicReduction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicOrder

/-! # Read a rotation trace at any one residue -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (subst_zeroMat zeroMat_at)
open RationalBorderScale (border)
open RationalDeterminantOrder (border_diag_at)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum_ext termwiseEq term)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_id matTrace_zero diagSumBody inst2_diagSumBody)
open RationalNegacyclic (border_off)
open RationalRowLookup (rows_at subst_selection)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m i j N a : PTm n}

theorem fixed_step (i : PTm n) (pos : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (e : Γ ⊢[PRAAx] rem (j+a) N ≐ rem j N) :
    Γ ⊢[PRAAx] rem (i+a) N ≐ rem i N := by
  have z := rem_of_balanced_add pos (add_comm a j) (zero_add j) (.eqRefl _) e
  exact (rem_add_congr pos (.eqRefl _) z).eqTrans (congrAp2 remF (add_zero i) (.eqRefl _))

theorem rotation_hit (pos : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (e : Γ ⊢[PRAAx] rem (j+a) N ≐ rem j N) :
    Γ ⊢[PRAAx] rotationTrace N a ≐ natCode N := by
  refine Prf.eqTrans ?_ (matTrace_id N)
  refine sum_ext diagSumBody diagSumBody N _ _ ?_
  unfold termwiseEq
  ipra_enter [hi] with [pos,e] using [term,inst2_diagSumBody,subst_cell,subst_rationalEq,
    subst_selection,subst_rotate,subst_identityMat,subst_ap2]
  ipra_scope i sh _
  have eq := (rotate_at (sh a) hi).eqTrans
    ((fixed_step i pos e).eqTrans (Division.div_mod_of_lt pos hi).andE₂)
  exact rationalEq_of_eq ((rows_at _ _ hi hi).eqTrans (cell_congr (.eqRefl _) eq (.eqRefl _)))

theorem rotation_miss (pos : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (ne : Γ ⊢[PRAAx] neg (rem (j+a) N ≐ rem j N)) :
    Γ ⊢[PRAAx] rotationTrace N a ≐ scalarZero := by
  refine Prf.eqTrans ?_ (matTrace_zero N)
  refine sum_ext diagSumBody diagSumBody N _ _ ?_
  unfold termwiseEq
  ipra_enter [hi] with [pos,ne] using [term,inst2_diagSumBody,subst_cell,subst_rationalEq,
    subst_selection,subst_rotate,subst_zeroMat,subst_ap2]
  ipra_scope i sh _
  have eq := rotate_at (sh a) hi
  have fit := lt_congr eq.eqSymm (.eqRefl _) (div_mod_at pos).andE₂
  have low := (Division.div_mod_of_lt pos hi).andE₂
  refine rationalEq_of_eq ((rows_at _ _ hi hi).eqTrans
    ((identityMat_off _ _ _ fit hi (.impI ?_)).eqTrans (zeroMat_at _ _ _ _ hi hi).eqSymm))
  exact ne.wk.impE (fixed_step _ pos.wk (eq.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans low.wk.eqSymm)))

theorem rotation_entry (pos : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (e : Γ ⊢[PRAAx] rem (j+a) N ≐ rem i N) :
    Γ ⊢[PRAAx] rotationTrace N a ≐ cell (border N N) (rem i N) (rem j N) := by
  have hi := (div_mod_at (x := i) pos).andE₂
  have hj := (div_mod_at (x := j) pos).andE₂
  ipra_rcases eq_or_ne (rem i N) (rem j N) as hit | miss with [pos,e,hi,hj]
  · refine (rotation_hit pos (e.eqTrans hit)).eqTrans ?_
    ipra_rw [hit] using [subst_cell]
    exact (border_diag_at _ hj).eqSymm
  exact (rotation_miss pos (.impI (miss.wk.impE (e.wk.eqSymm.eqTrans .hyp0)))).eqTrans
    (border_off _ hi hj miss).eqSymm

#print axioms rotation_entry

end LeanProofs.IPRA.Analysis.RationalCyclotomic
