import IPRADerivations.Algebra.FiniteSeries.WeightedSum
import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.JetMapSums

/-! # Map weighted series through a coefficient homomorphism -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scaleFamily (f : PTm 2) (Q D p I x : PTm n) :=
  Fm.all (homScale f (Syn.shift Q) (Syn.shift D) (Syn.shift p) (Syn.shift I) (Syn.shift x) (var 0) (var 0))
omit [Coefficients] in
ipra_subst scaleFamily [subst_homScale,Syn.subst_shift,Syn.shift_subst]

theorem scale_family_at (f : PTm 2) (Q D p I x a : PTm n)
    (scales : Γ ⊢[PRAAx] scaleFamily f Q D p I x) :
    Γ ⊢[PRAAx] homScale f Q D p I x a a := by
  ipra_elim scales at a using [scaleFamily,subst_homScale]

theorem jet_map_weighted (f a b : PTm 2) (Q D R S p I r s x N m W y z : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (scales : Γ ⊢[PRAAx] scaleFamily f Q D p I x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 a (var 0) (Syn.shift y)) ≐
        inst2 b (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap f N x (weightedSum a Q D N m W y) ≐ weightedSum b p I N m W z := by
  unfold weightedSum
  refine jet_map_sum f (weightedBody a) (weightedBody b) Q D R S p I r s x N m
    (weightedData Q D N W y) (weightedData p I N W z) h ?_
  ipra_enter [hi] with [scales] using [subst_weightedData,subst_scaleFamily]
  ipra_scope i sh Δ shifting [Q,D,p,I,N,W,x,y,z]
  have scale := scale_family_at f Q' D' p' I' x' (entry W' i) scales
  have eq := weighted_at (Γ := Δ) a Q' D' N' W' y' i
  refine (jet_map_congr f N' x' eq).eqTrans ?_
  refine (jet_map_scale f Q' D' p' I' x' N' _ (inst2 a i y') scale).eqTrans ?_
  exact (jet_scale_congr _ _ _ (.eqRefl _) (rows.allOpen.wk.impE hi)).eqTrans
    (weighted_at b p' I' N' W' z' i).eqSymm

#print axioms scale_family_at
#print axioms jet_map_weighted

end LeanProofs.IPRA.Algebra.FiniteSeries
