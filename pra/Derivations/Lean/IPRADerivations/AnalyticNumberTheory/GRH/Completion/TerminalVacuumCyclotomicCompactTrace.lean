import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPrimitiveLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicExactDegree
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums

/-! The masked Ramanujan fold and the compact primitive label fold
sample exactly the same cyclotomic power observations. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompactTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open CharacterRootObservation (rootSample subst_rootSample rootSample_canonical)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open GaussianRationalBlockSums (filteredData selectedBody maskBody filtered_sum selected_list_at mask_zero mask_kept)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalNaturalScale (natScale natScale_congr natScale_one_canonical natScale_zero)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qadd_sub_cancel)
open TerminalVacuumCyclotomicPrimitiveLabels (label labels subst_label count_exact)
open TerminalVacuumRamanujanMobius (data subst_data trace unitBody unit_at)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (list_length)
open LeanProofs.IPRA.Foundations.BoundedReflection (eqb_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerSample (p P k j : PTm n) := rootSample p P (rem (k*j) P)
def powerBody : PTm 2 :=
  powerSample (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def compactTerm (p P k r : PTm n) := powerSample p P k (label P r)
def compactBody : PTm 2 :=
  compactTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def powerTrace (p P k : PTm n) := sum compactBody (phi P) (data p P k)

ipra_subst powerSample [subst_rootSample,rem]
ipra_subst compactTerm [subst_powerSample,subst_label]
ipra_subst powerTrace [subst_data,phi,subst_ap2]

theorem power_at (p P k i : PTm n) :
    Γ ⊢[PRAAx] inst2 powerBody i (data p P k) ≐ powerSample p P k i := by
  simp only [powerBody,inst2,subst_powerSample,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have rest := snd_pair (Γ := Γ) p (pairT P k)
  ipra_congr (powerSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst rest).eqTrans (fst_pair P k),(congrSnd rest).eqTrans (snd_pair P k),.eqRefl i]
    using [subst_powerSample]

theorem compact_at (p P k i : PTm n) :
    Γ ⊢[PRAAx] inst2 compactBody i (data p P k) ≐ compactTerm p P k i := by
  simp only [compactBody,inst2,subst_compactTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have rest := snd_pair (Γ := Γ) p (pairT P k)
  ipra_congr (compactTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst rest).eqTrans (fst_pair P k),(congrSnd rest).eqTrans (snd_pair P k),.eqRefl i]
    using [subst_compactTerm]

private theorem mask_at (p P k i : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskBody totBody powerBody) i (pairT P (data p P k)) ≐
      natScale (eqb (gcd i P) one) (powerSample p P k i) := by
  let b := eqb (gcd i P) one
  let z := powerSample p P k i
  have read : inst2 totBody i P = b := inst2_tot i P
  refine .orE (eqb_cases (gcd i P) one) ?_ ?_
  · have off : (b ≐ zero) :: Γ ⊢[PRAAx] inst2 totBody i P ≐ zero := by simpa only [read] using (Prf.hyp0 : (b ≐ zero) :: Γ ⊢[PRAAx] b ≐ zero)
    have masked := mask_zero totBody powerBody P (data p P k) i off
    have scaled : (b ≐ zero) :: Γ ⊢[PRAAx] natScale b z ≐ qzero :=
      (natScale_congr Prf.hyp0 (.eqRefl z)).eqTrans (natScale_zero z)
    exact masked.eqTrans scaled.eqSymm
  · have live : (b ≐ one) :: Γ ⊢[PRAAx] neg (inst2 totBody i P ≐ zero) := by
      rw [read]
      exact .impI (succ_ne_zero (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))
    have kept := mask_kept totBody powerBody P (data p P k) i live
    have scaled : (b ≐ one) :: Γ ⊢[PRAAx] natScale b z ≐ z :=
      (natScale_congr Prf.hyp0 (.eqRefl z)).eqTrans
        (natScale_one_canonical z (rootSample_canonical _ _ _))
    exact kept.eqTrans ((power_at p P k i).eqTrans scaled.eqSymm)

private theorem ends_equal (p P k : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] inst2 (maskBody totBody powerBody) P (pairT P (data p P k)) ≐
      inst2 (maskBody totBody powerBody) zero (pairT P (data p P k)) := by
  have step := Primes.eq_succ_pred (GaussianCompactRiemannName.positive_as_successor P hP)
  have m := CyclotomicExactDegree.rem_self_pos step
  have g : Γ ⊢[PRAAx] gcd P P ≐ gcd zero P := by
    refine (Euler.gcd_remainder_left step P).eqSymm.eqTrans ?_
    exact DiophantineNumberTheory.GcdNormalize.congrGcd m (.eqRefl P)
  have t1 := Combinatorics.Binomial.rem_zero_of_eq step (mul_comm k P)
  have t0 : Γ ⊢[PRAAx] rem (k*zero) P ≐ zero := (congrAp2 remF (mul_zero k) (.eqRefl P)).eqTrans (rem_zero P)
  have obs : Γ ⊢[PRAAx] powerSample p P k P ≐ powerSample p P k zero := by
    unfold powerSample
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,t1.eqTrans t0.eqSymm] using [subst_rootSample]
  have mask : Γ ⊢[PRAAx] eqb (gcd P P) one ≐ eqb (gcd zero P) one := by
    ipra_congr (eqb (var 0) one : PTm 1) with [g] using [subst_eqb,one]
  exact (mask_at p P k P).eqTrans ((natScale_congr mask obs).eqTrans (mask_at p P k zero).eqSymm)

private theorem mask_to_trace (p P k : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] sum (maskBody totBody powerBody) P (pairT P (data p P k)) ≐ trace p P k := by
  let f := maskBody totBody powerBody
  let x := pairT P (data p P k)
  let a := inst2 f zero x
  let L := sum f P x
  let R := sum (shiftBody f) P x
  have sides : Γ ⊢[PRAAx] qadd a L ≐ qadd a R :=
    (GaussianReciprocalHorner.qadd_commutative a L).eqTrans
      ((qadd_congr (.eqRefl L) (ends_equal p P k hP).eqSymm).eqTrans
        ((GaussianRationalFiniteSum.sum_succ f P x).eqSymm.eqTrans
          (GaussianRationalFiniteSum.sum_shift_first f P x)))
  have left : Γ ⊢[PRAAx] L ≐ R :=
    (qadd_sub_cancel a L (sum_canonical f P x)).eqSymm.eqTrans
      ((qsub_congr sides (.eqRefl a)).eqTrans (qadd_sub_cancel a R (sum_canonical _ _ _)))
  refine left.eqTrans ?_
  change Γ ⊢[PRAAx] sum (shiftBody f) P x ≐ sum unitBody P (data p P k)
  ipra_qsum_congr [_hi] using [x,subst_data]
  ipra_scope i sh Δ
  exact (mask_at (sh p) (sh P) (sh k) (succ i)).eqTrans
    (unit_at (sh p) (sh P) (sh k) i).eqSymm

/-- The exact trace over stored primitive labels is the masked Ramanujan sum. -/
theorem power_trace_eq (p P k : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] powerTrace p P k ≐ trace p P k := by
  let f := selectedBody totBody powerBody
  let x := data p P k
  let y := filteredData P P x
  have len : Γ ⊢[PRAAx] rank totBody P P ≐ phi P :=
    (list_length totBody P P).eqSymm.eqTrans (count_exact P)
  have rows : Γ ⊢[PRAAx] powerTrace p P k ≐ sum f (phi P) y := by
    ipra_qsum_congr [hi] using [powerTrace,x,y,subst_data,GaussianRationalBlockSums.subst_filteredData,phi,subst_ap2]
    ipra_scope i sh Δ
    have count : Δ ⊢[PRAAx] rank totBody (sh P) (sh P) ≐ phi (sh P) :=
      (list_length totBody (sh P) (sh P)).eqSymm.eqTrans (count_exact (sh P))
    have chosen := selected_list_at totBody powerBody (sh P) (sh P) (data (sh p) (sh P) (sh k)) i
      (lt_congr (.eqRefl _) count.eqSymm hi)
    exact (compact_at (sh p) (sh P) (sh k) i).eqTrans
      (((power_at (sh p) (sh P) (sh k) (label (sh P) i)).eqSymm).eqTrans chosen.eqSymm)
  exact rows.eqTrans ((sum_index_congr f len.eqSymm (.eqRefl _)).eqTrans
    ((filtered_sum totBody powerBody P P x).eqTrans (mask_to_trace p P k hP)))

#print axioms power_trace_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompactTrace
