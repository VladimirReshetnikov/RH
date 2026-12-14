import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffAll

/-! Store a complete powered pairing as a series with one lifted vector at every index in the radix box. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairedParams (p F S H M d N b m s t r k : PTm n) :=
  pairT (pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT M d) (pairT N b)))
    (pairT (pairT (pairT m s) (pairT t r)) k)
ipra_subst pairedParams

def pairedCoordBody : PTm 2 :=
  let y := sndT (var 1)
  let a := fstT (fstT y)
  let b := sndT (fstT y)
  let c := fstT (sndT y)
  pairedCoefficient (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b))
    (fstT (fstT c)) (sndT (fstT c)) (fstT (sndT c)) (sndT (sndT c))
    (sndT (sndT y)) (fstT (var 1)) (var 0)

theorem paired_coord_body_at (p F S H M d N b m s t r k j l : PTm n) :
    Γ ⊢[PRAAx] inst2 pairedCoordBody l (pairT j (pairedParams p F S H M d N b m s t r k)) ≐
      pairedCoefficient p F S H M d N b m s t r k j l := by
  ipra_eval [pairedCoordBody,pairedParams,subst_pairedCoefficient]

def pairedTermBody : PTm 2 :=
  pairT (var 0) (sequence pairedCoordBody (fstT (var 1)) (pairT (var 0) (sndT (var 1))))

def pairedSeries (p F S H M d N b m s t r k : PTm n) :=
  make pairedTermBody (pw (succ d) N) (pairT F (pairedParams p F S H M d N b m s t r k))
ipra_subst pairedSeries [subst_make]

theorem paired_count (p F S H M d N b m s t r k : PTm n) :
    Γ ⊢[PRAAx] count (pairedSeries p F S H M d N b m s t r k) ≐ pw (succ d) N :=
  count_make _ _ _

theorem paired_term_at (p F S H M d N b m s t r k j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) :
    Γ ⊢[PRAAx] term (pairedSeries p F S H M d N b m s t r k) j ≐
      pairT j (sequence pairedCoordBody F (pairT j (pairedParams p F S H M d N b m s t r k))) := by
  refine (term_make _ _ _ _ hj).eqTrans ?_
  ipra_eval [pairedTermBody,subst_sequence]

theorem paired_exponent (p F S H M d N b m s t r k j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) :
    Γ ⊢[PRAAx] exponent (pairedSeries p F S H M d N b m s t r k) j ≐ j :=
  (congrFst (paired_term_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj)).eqTrans (fst_pair _ _)

theorem paired_coordinate (p F S H M d N b m s t r k j l : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (vector (pairedSeries p F S H M d N b m s t r k) j) l ≐
      pairedCoefficient p F S H M d N b m s t r k j l := by
  have v := (congrSnd (paired_term_at p F S H M d N b m s t r k j hj)).eqTrans (snd_pair _ _)
  exact (entry_congr v (.eqRefl l)).eqTrans ((sequence_decode pairedCoordBody hl).eqTrans
    (paired_coord_body_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

#print axioms paired_coord_body_at
#print axioms paired_count
#print axioms paired_term_at
#print axioms paired_exponent
#print axioms paired_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
