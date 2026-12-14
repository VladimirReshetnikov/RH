import IPRADerivations.Algebra.FiniteSeries.Coefficients

/-! # A table of scaled character powers and a constant weight vector

Rows run over the exponents and columns over the evaluation points.
No assumptions on the points are required to read the table. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def constantWeights (m a : PTm n) := sequence (var 1) m a
ipra_subst constantWeights [subst_sequence]

theorem constant_weight_at (m a h : PTm n) (hh : Γ ⊢[PRAAx] lt h m) :
    Γ ⊢[PRAAx] entry (constantWeights m a) h ≐ a :=
  sequence_decode (var 1) hh

variable [Coefficients]

private def characterCell : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let mult := coeffMul (fstT a) (sndT a) (fstT b) (sndT b)
  let pow := coeffPower (fstT a) (sndT a) (fstT b) (sndT b)
  mult (fstT c) (pow (entry (sndT c) (var 0)) (sndT (sndT (var 1))))

private def characterRow : PTm 2 :=
  sequence characterCell (sndT (sndT (var 1)))
    (pairT (fstT (var 1)) (pairT (fstT (sndT (var 1))) (var 0)))

def characterTable (p F R S t m U X : PTm n) :=
  sequence characterRow m (pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT U X) t))
omit [Coefficients] in
ipra_subst characterTable [subst_sequence]

theorem character_entry (p F R S t m U X h u : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hu : Γ ⊢[PRAAx] lt u t) :
    Γ ⊢[PRAAx] entry (entry (characterTable p F R S t m U X) h) u ≐
      coeffMul p F R S U (coeffPower p F R S (entry X u) h) := by
  have row : Γ ⊢[PRAAx] entry (characterTable p F R S t m U X) h ≐
      sequence characterCell t (pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT U X) h)) := by
    refine (sequence_decode characterRow hh).eqTrans ?_
    ipra_eval [characterRow,subst_sequence]
  refine (entry_congr row (.eqRefl _)).eqTrans ((sequence_decode characterCell hu).eqTrans ?_)
  ipra_eval [characterCell,subst_coeffMul,subst_coeffPower,subst_entry]

#print axioms subst_constantWeights
#print axioms constant_weight_at
#print axioms subst_characterTable
#print axioms character_entry

end LeanProofs.IPRA.Algebra.FiniteSeries
