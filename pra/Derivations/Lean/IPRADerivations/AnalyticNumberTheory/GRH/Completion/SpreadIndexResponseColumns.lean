import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexResponsePolynomial

/-! # Read the class estimates directly at a polynomial sample

The addressed group elements and the filled responses use one
common sample z. For each translate the columns of the response
can be bounded by a chain of coefficient matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianColumnTransfer (same ceiling chain initial_columns)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalAddressScale (read subst_read)
open RationalPolynomialDot (value subst_value)
open TerminalLatticeSource (observed subst_observed)
open TerminalRowGramHadamardSchedule (columnCaps subst_columnCaps column_caps_at)
open TerminalThetaPolynomial (group subst_group)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E F L U u P m b c N G X i z R t D : PTm n}

def projectorAt (L U m G z : PTm n) := Fm.all (lt (var 0) (Syn.shift G) ⟶
  bounded (value (read (Syn.shift L) (cell (group (Syn.shift U)) (var 0) zero))
    (pred (Syn.shift m)) (Syn.shift z)) (Syn.shift G) one)

ipra_subst projectorAt [Syn.subst_shift,Syn.shift_subst,subst_group,subst_cell,subst_value,subst_read]

theorem projector_coefficients (N X : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] projectorAt L U m G (entry (observed F m u) i)) :
    Γ ⊢[PRAAx] TerminalRestrictedMetric.coefficients (selected (pool F m L u) U N G X) m i G := by
  unfold TerminalRestrictedMetric.coefficients
  ipra_enter [ht] with [hi,h] using [subst_cell,subst_group,subst_selected,subst_pool,
    subst_projectorAt,subst_entry,subst_observed,TerminalGeneratorProjection.subst_target,subst_bounded]
  ipra_scope t sh Δ shifting [F,L,U,u,N,X,G]
  have y := sampled_group F' L' U' u' N' X' hi ht
  ipra_specialize h at t as v with [ht] using [projectorAt,subst_value,subst_read,subst_group]
  exact bound_congr y.eqSymm (.eqRefl G') (.eqRefl one) v

theorem response_columns {A C S W H l : PTm n} {a : ZT n} (hd : Γ ⊢[PRAAx] le one D)
    (v : Γ ⊢[PRAAx] columnCaps one (entry A zero) b (entry S zero) zero (ceiling D (RationalSupMetric.coordinate H zero)))
    (steps : Γ ⊢[PRAAx] chain A C S W H b D l)
    (width : Γ ⊢[PRAAx] le X (entry S l))
    (out : Γ ⊢[PRAAx] same (responseSample E L U m b N X t z) (entry A l) b X)
    (fit : Γ ⊢[PRAAx] zle (RationalSupMetric.coordinate H l + ZT.ofNat one) a) :
    Γ ⊢[PRAAx] columnCaps one (responseSample E L U m b N X t z) b X zero (ceiling D a) :=
  initial_columns hd v steps width out fit

theorem energy_of_columns
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      columnCaps one (responseSample (Syn.shift E) (Syn.shift L) (Syn.shift U) (Syn.shift m)
        (Syn.shift b) (Syn.shift N) (Syn.shift X) (var 0) (Syn.shift z))
        (Syn.shift b) (Syn.shift X) zero (Syn.shift R))) :
    Γ ⊢[PRAAx] energyAt E L U m b N G X z R := by
  unfold energyAt
  ipra_enter [ht]
  have v := h.allOpen.wk.impE ht
  ipra_enter [hx] with [v] using [subst_columnCaps,subst_responseSample,subst_responseCost]
  exact column_caps_at _ _ _ _ _ _ _ v hx

def polynomialTests (E L P m c b N G X z R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    let U := cell (Syn.shift P) (var 0) zero
    projectorAt (Syn.shift L) U (Syn.shift m) (Syn.shift G) (Syn.shift z) ⋏
    energyAt (Syn.shift E) (Syn.shift L) U (Syn.shift m) (Syn.shift b)
      (Syn.shift N) (Syn.shift G) (Syn.shift X) (Syn.shift z) (Syn.shift R))

ipra_subst polynomialTests [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_projectorAt,subst_energyAt]

theorem template_of_polynomial (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] polynomialTests E L P m c b N G X (entry (observed F m u) i) R) :
    Γ ⊢[PRAAx] templateEnergy E (pool F m L u) P m i c b N G X R := by
  unfold templateEnergy
  ipra_enter [hj] with [hi,h] using [subst_selected,subst_cell,subst_pool,subst_entry,subst_observed,
    subst_polynomialTests,TerminalRestrictedMetric.subst_coefficients,
    TerminalRestrictedResponse.subst_tests]
  ipra_scope j sh Δ shifting [N,X]
  ipra_specialize h at j as q with [hj] using [polynomialTests,subst_projectorAt,subst_energyAt]
  exact .andI (projector_coefficients N' X' hi q.andE₁) (tests_of_energy hi q.andE₂)

#print axioms projector_coefficients
#print axioms response_columns
#print axioms energy_of_columns
#print axioms template_of_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
