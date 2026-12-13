import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionMeanSlots

/-! Compute the diagonal row norm from the actual scalar products and sum entrywise estimates. The retained slots may carry arbitrary energy. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadGramError (sub_congr)
open SpreadOrthogonalProjector (adjoint adjoint_at)
open SpreadMatrixCompression (rowGram)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Ω : Set (Fm PTm n)} {Γ : List (Fm PTm n)}

def small (a x : PTm n) := positive (qsub a (qmul x (point x)))

theorem entry_term (Z M d i j a : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] small a (cell Z i j)) :
    Γ ⊢[PRAAx] positive (qsub a (inst2 scalarBody j (scalarData Z (adjoint Z M d) i i))) :=
  positive_congr (sub_congr (.eqRefl _) ((scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (adjoint_at _ _ _ _ _ hi hj))).eqSymm) h

theorem row_cost (Z M d i a : PTm n) (max : Maximal Consistent Ω) (hi : lt i M ∈ Ω)
    (h : ∀ j : PTm n, lt j d ∈ Ω → small a (cell Z i j) ∈ Ω) :
    positive (qsub (qmul (naturalPoint d) a) (cell (rowGram Z M d) i i)) ∈ Ω := by
  let v := scalarData Z (adjoint Z M d) i i
  have t : ∀ j : PTm n, lt j d ∈ Ω → positive (qsub a (inst2 scalarBody j v)) ∈ Ω := by
    intro j hj
    let Δ := [lt i M,lt j d,small a (cell Z i j)]
    have get (k : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get k := .hyp (List.get_mem _ _)
    exact close max (Γ := Δ) (by simp [Δ,Uses,hi,hj,h j hj])
      (entry_term _ _ _ _ _ _ (get 0) (get 1) (get 2))
  have b := uniform_mem _ _ _ _ max t
  let u := qmul (naturalPoint d) a
  let x := GaussianRationalFiniteSum.sum scalarBody d v
  let Δ := [lt i M,positive (qsub u x)]
  have ok : Uses Ω Δ := by simp [Δ,u,x,Uses,hi,b]
  have e : Δ ⊢[PRAAx] lt i M := Prf.hyp0
  exact close max ok (positive_congr (sub_congr (.eqRefl _)
    (right_map_cell _ _ _ _ _ _ _ e e).eqSymm) Prf.hyp1)

theorem slot_bound (D K C c j : PTm n) (h : Γ ⊢[PRAAx] le D K)
    (hc : Γ ⊢[PRAAx] lt c C) (hj : Γ ⊢[PRAAx] lt j (monus K D)) :
    Γ ⊢[PRAAx] lt (K*c+(D+j)) (K*C) := by
  have u := eq_add_of_le h
  have b : Γ ⊢[PRAAx] lt (D+j) K := lt_congr (.eqRefl _) u.eqSymm (by ipra_le sl hj)
  exact lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (mul_comm _ _)
    (Order.mul_add_lt_mul hc b)

#print axioms entry_term
#print axioms row_cost
#print axioms slot_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
