import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramCoordinates

/-! A single unit filling preserves the first canonical coordinate, even
when the number of classes and columns is not known exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianRationalHorner (canonical)
open GaussianScalarColumnSelection (cell_congr)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalGeneratorFilling (filled)
open TerminalSourceShortNorm (stacked_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filled_scalar (F X c b N k z : PTm n)
    (hb : Γ ⊢[PRAAx] b ≐ one) (hn : Γ ⊢[PRAAx] N ≐ one)
    (hc : Γ ⊢[PRAAx] le one c) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] cell (matrix F b N) zero zero ≐ qone)
    (coord : Γ ⊢[PRAAx] cell (coordinates X c N k) zero zero ≐ z)
    (canon : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] cell (filled F X c b N k) zero zero ≐ z := by
  let A := matrix F b N
  have bpos := le_congr (.eqRefl _) hb.eqSymm (le_refl one)
  have npos := le_congr (.eqRefl _) hn.eqSymm (le_refl one)
  have x := (coordinate_at X c N k zero zero (Common.one_le_mul _ _ npos hc) hk).eqSymm.eqTrans coord
  have e := div_mod_unique_at (Common.pos_of_one_le npos)
    (show Γ ⊢[PRAAx] zero ≐ N*zero+zero by ipra_ring) npos
  unfold readCell at x
  ipra_rw [e.andE₁,e.andE₂] at x using [subst_cell,subst_entry]
  have read := (scalar_body_at A (entry X zero) zero zero zero).eqTrans
    ((qmul_congr hf x).eqTrans (one_mul_canonical z canon))
  have single := GaussianRationalFiniteSum.sum_singleton scalarBody _ read canon
  have start : Γ ⊢[PRAAx] zero ≐ b*zero+zero := by ipra_ring
  exact (cell_congr (.eqRefl _) start (.eqRefl _)).eqTrans
    ((stacked_row_at A X c b N k zero zero zero bpos hc bpos hk).eqTrans
      ((right_map_cell A (entry X zero) b N k zero zero bpos hk).eqTrans
        ((GaussianRationalFiniteSum.sum_index_congr scalarBody hn
          (.eqRefl (scalarData A (entry X zero) zero zero))).eqTrans single)))

#print axioms filled_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
