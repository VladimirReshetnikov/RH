import IPRADerivations.Algebra.FiniteSeries.GapFamily
import IPRADerivations.Algebra.FiniteSeries.PairingGap

/-! # Exchange integer multiplicities with each index of the gap series -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def pairedGap (p F R S N t M Z W m e j C : PTm n) :=
  jetAct p F R S N C (jetPower p F R S N (formPairing p F R S N t M Z W e m) (pw p j))
omit [Coefficients] in
ipra_subst pairedGap [subst_jetAct,subst_jetPower,subst_formPairing,pw]

theorem gap_edge_sum [ModularCoefficients] (p F R S N t M Z E Λ r d W m j i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] weightedSum formEdgeBody p F N m W (pairT i (pairT j (familyData p F R S N t M Z E Λ r d))) ≐
      pairedGap p F R S N t M Z W m (entry E i) j (coeffScale p F one (entry (entry Λ i) j)) := by
  refine pairing_gap formEdgeBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR ?_
  ipra_enter [_hh] using [subst_familyData,subst_coeffScale,subst_entry]
  exact form_edge_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem gap_row_exchange [ModularCoefficients] (g : PTm 2) (p F R S N t M Z E Λ r d W m j y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (edges : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      pairedGap (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
        (Syn.shift t) (Syn.shift M) (Syn.shift Z) (Syn.shift W) (Syn.shift m)
        (entry (Syn.shift E) (var 0)) (Syn.shift j)
        (coeffScale (Syn.shift p) (Syn.shift F) one (entry (entry (Syn.shift Λ) (var 0)) (Syn.shift j))) ≐
          inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] weightedSum formRowBody p F N m W (pairT j (familyData p F R S N t M Z E Λ r d)) ≐ jetSum g p F N r y := by
  refine weighted_columns formRowBody g gapEdge formEdgeBody rowArgs p F N m r W _ _
    (pairT j (familyData p F R S N t M Z E Λ r d)) (le_trans Common.one_le_two hp.andE₁) ?_ ?_ ?_
  · ipra_enter [_hh] using [subst_familyData]
    ipra_rw [form_row_at,row_args_at] using [subst_jetSum]
  · ipra_enter [hi] with [hp,hF,hR] using [subst_prime,pw,subst_familyData]
    exact ((gap_edge_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR).eqTrans
      (edges.allOpen.wk.impE hi)).eqSymm
  · ipra_enter [_hh,_hi] using [subst_familyData]
    ipra_rw [row_args_at] using [subst_inst2]
    exact (gap_edge_at _ _ _ _ _ _ _ _ _ _ _).eqTrans
      (form_edge_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm

/-- Sum the same gap series on each form, counting multiplicity. -/
def gapFamily (p F R S N t M Z E Λ r d W m : PTm n) :=
  weightedSum formSeriesBody p F N m W (familyData p F R S N t M Z E Λ r d)
omit [Coefficients] in
ipra_subst gapFamily [subst_weightedSum,subst_familyData]

theorem gap_family_exchange (g : PTm 2) (p F R S N t M Z E Λ r d W m y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      weightedSum formRowBody (Syn.shift p) (Syn.shift F) (Syn.shift N) (Syn.shift m) (Syn.shift W)
        (pairT (var 0) (familyData (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift t) (Syn.shift M)
          (Syn.shift Z) (Syn.shift E) (Syn.shift Λ) (Syn.shift r) (Syn.shift d))) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] gapFamily p F R S N t M Z E Λ r d W m ≐ jetSum g p F N d y := by
  refine weighted_columns formSeriesBody g gapIndex formRowBody familyArgs p F N m d W _ _
    (familyData p F R S N t M Z E Λ r d) hp ?_ ?_ ?_
  · ipra_enter [_hh] using [subst_familyData]
    ipra_rw [form_series_at,family_args_at] using [subst_jetSum]
  · ipra_enter [hj]
    exact (rows.allOpen.wk.impE hj).eqSymm
  · ipra_enter [_hh,_hj] using [subst_familyData]
    ipra_rw [family_args_at] using [subst_inst2]
    exact (gap_index_at _ _ _ _ _ _ _ _ _ _).eqTrans
      (form_row_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms gap_edge_sum
#print axioms gap_row_exchange
#print axioms gap_family_exchange

end LeanProofs.IPRA.Algebra.FiniteSeries
