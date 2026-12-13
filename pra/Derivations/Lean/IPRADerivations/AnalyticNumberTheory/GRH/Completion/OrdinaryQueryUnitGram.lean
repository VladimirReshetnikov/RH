import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitValue

/-! Compute the unweighted Gram of the actual singleton reference at the
clocked mesh, including the dependence on the orbit accuracy. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample referenceAt)
open NearRowsCofinal (cutoffCoordinate)
open SpreadRamifiedBudget (accuracy)
open TerminalRateAccount (Exponents)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (subst_qmul)
open GaussianRationalFiberVandermonde (subst_delta)
open SpreadOrthogonalProjector (gram)
open SpreadPacketLiteral (column exact_gram)

theorem singleton_gram {n : ℕ} {Δ : List (Fm PTm n)} (Y b m B : PTm n)
    (hb : Δ ⊢[PRAAx] b ≐ one) (hm : Δ ⊢[PRAAx] m ≐ one)
    (first : Δ ⊢[PRAAx] cell Y zero zero ≐ naturalPoint B) :
    Δ ⊢[PRAAx] cell (gram Y b m) zero zero ≐ naturalPoint (B*B) := by
  have col : Δ ⊢[PRAAx] column Y b B zero := by
    unfold column
    ipra_enter [hi] with [hb,first] using [subst_cell,subst_naturalPoint,subst_qmul,subst_delta]
    ipra_scope i sh Γ shifting [Y,b,B]
    have e := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) hb hi)) (zero_le _)
    ipra_rw [e] using [subst_cell,subst_qmul,subst_delta]
    exact first.eqTrans (diagonal B').eqSymm
  have h := le_congr (.eqRefl _) hm.eqSymm (le_refl one)
  exact (exact_gram Y b m B zero zero h h
    (le_congr hm.eqSymm hb.eqSymm (le_refl one)) col col).eqTrans (diagonal _)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
variable {Γ : List (Fm PTm 1)}
variable (p : OrbitSample s t) (A C X : PTm 1) (c : ZT 1) (g v : Exponents)

theorem rows : let q := sample p A C X c g v
    Γ ⊢[PRAAx] q.data.rows*q.a.classes ≐ one :=
  (congrMul (filling p A C X c g v).andE₁ (sizes p A C X c g v).andE₁).eqTrans (one_mul _)

theorem actual_gram (degree : Γ ⊢[PRAAx] le one p.a.degree)
    (hb : Γ ⊢[PRAAx] le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t))
    (hr : Γ ⊢[PRAAx] le one (sample p A C X c g v).r) :
    let q := sample p A C X c g v
    let Y := referenceAt q.data q.L q.r q.u q.i
    let B := accuracy (TerminalJoinNearBound.base s cutoffCoordinate t)
    Γ ⊢[PRAAx] cell (gram Y (q.data.rows*q.a.classes) q.a.columns) zero zero ≐ naturalPoint (B*B) :=
  singleton_gram _ _ _ _ (rows p A C X c g v) (columns p A C X c g v)
    (value p A C X c g v degree hb hr)

#print axioms singleton_gram
#print axioms rows
#print axioms actual_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket
