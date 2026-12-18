import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalMeanCorrelation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation

/-! # Gaussian correlation matrices of real vectors

The Gaussian fold of the products of a conjugate vector with its
translates equals the real-axis embedding of the rational correlation
sum. The entry program can use an independent parameter layout. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalSignedPairing

open_ipra
open GaussianRationalConjugation (point point_embed subst_point)
open GaussianRationalFubini (row rowFirst row_entry row_sum_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)
open RationalGaussianRealPart (embedBody embed_congr embed_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T : PTm 3} {P H : PTm 2} {N K x y z g : PTm n}

def embeddedRow (T : PTm 3) (P H : PTm 2) (N x y z g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst3 T (Syn.shift g) (var 0) (Syn.shift x) ≐
      qmul (point (inst2 (embedBody H) (var 0) (Syn.shift y)))
        (inst2 (embedBody H) (inst2 P (var 0) (pairT (Syn.shift g) (Syn.shift z))) (Syn.shift y)))

def embeddedEntries (T : PTm 3) (P H : PTm 2) (N K x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ embeddedRow T P H (Syn.shift N)
    (Syn.shift x) (Syn.shift y) (Syn.shift z) (var 0))

ipra_subst embeddedRow [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_inst3,subst_qmul,subst_point]
ipra_subst embeddedEntries [Syn.shift_subst,Syn.subst_shift,subst_embeddedRow]

private theorem lookup (F : PTm 2) (i y : PTm n) :
    inst2 (embedBody F) i y = embed (inst2 F i y) := by
  simp only [embedBody,inst2,subst_embed]

theorem embedded_row (h : Γ ⊢[PRAAx] embeddedRow T P H N x y z g) :
    Γ ⊢[PRAAx] row T g N x ≐ embed (dot H (moved P H) N y (pairT (pairT g z) y)) := by
  refine Prf.eqTrans ?_ (embed_sum _ _ _).eqSymm
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi]
  have e := h.allOpen.wk.impE hi
  rw [lookup,lookup] at e
  rw [← GaussianRationalFubini.row_body_at,lookup]
  refine (row_entry _ _ _ _).eqTrans (e.eqTrans ?_)
  refine (qmul_congr (point_embed _) (.eqRefl _)).eqTrans ((embed_multiply _ _).eqSymm.eqTrans ?_)
  exact embed_congr ((RationalAlgebra.multiply_congr (.eqRefl _) (moved_at _ _ _ _ _).eqSymm).eqTrans
    (dot_at _ _ _ _ _).eqSymm)

theorem embedded_correlations (h : Γ ⊢[PRAAx] embeddedEntries T P H N K x y z) :
    Γ ⊢[PRAAx] rowFirst T K N x ≐ embed (correlations P H N K z y) := by
  refine Prf.eqTrans ?_ (embed_sum _ _ _).eqSymm
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hg] using [subst_args]
  rw [← GaussianRationalFubini.row_sum_body_at,lookup]
  exact (row_sum_at _ _ _ _).eqTrans ((embedded_row (h.allOpen.wk.impE hg)).eqTrans
    (embed_congr (correlation_at _ _ _ _ _ _).eqSymm))

#print axioms embedded_correlations

end LeanProofs.IPRA.Analysis.RationalSignedPairing
