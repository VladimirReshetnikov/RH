import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.CoprimeMask
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNaturalSum
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootObservation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Expand the unit condition in the cyclotomic Fourier trace using
the exact Möbius divisor predicate. The two unsigned Gaussian sums
retain the same sampled root before transposing to divisor columns. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanMobius

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalFubini (row rowFirst columnFirst)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_add natScale_congr natScale_as_product
  subst_natScale)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open JacobiCoprimeMobius (divisorBody mask_expansion positiveMobius negativeMobius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P k : PTm n) := pairT p (pairT P k)

def sample (p P k j : PTm n) := rootSample p P (rem (k*succ j) P)

def unitTerm (p P k j : PTm n) := natScale (eqb (gcd (succ j) P) one) (sample p P k j)

def unitBody : PTm 2 :=
  unitTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def trace (p P k : PTm n) := sum unitBody P (data p P k)

def term (f : PTm 2) (p P k j d : PTm n) :=
  natScale (inst2 (divisorBody f) d (pairT P (succ j))) (sample p P k j)

def matrix (f : PTm 2) : PTm 3 :=
  term f (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

ipra_subst data
ipra_subst sample [subst_rootSample,rem]
@[simp] theorem subst_unitTerm {l : ℕ} (σ : Fin n → PTm l) (p P k j : PTm n) :
    Syn.subst σ (unitTerm p P k j) =
      unitTerm (Syn.subst σ p) (Syn.subst σ P) (Syn.subst σ k) (Syn.subst σ j) := by
  simp only [unitTerm,subst_natScale,subst_sample,subst_eqb,gcd,subst_ex2,one,PTm.subst_succ,PTm.subst_zero]
ipra_subst term [subst_natScale,subst_sample,subst_inst2]

theorem unit_at (p P k j : PTm n) :
    Γ ⊢[PRAAx] inst2 unitBody j (data p P k) ≐ unitTerm p P k j := by
  simp only [unitBody,inst2,subst_unitTerm,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have rest := snd_pair (Γ := Γ) p (pairT P k)
  ipra_congr (unitTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _,(congrFst rest).eqTrans (fst_pair P k),(congrSnd rest).eqTrans (snd_pair P k),.eqRefl j]
    using [subst_unitTerm]

theorem matrix_at (f : PTm 2) (p P k j d : PTm n) :
    Γ ⊢[PRAAx] inst3 (matrix f) j d (data p P k) ≐ term f p P k j d := by
  simp only [matrix,inst3,subst_term,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  unfold data
  have rest := snd_pair (Γ := Γ) p (pairT P k)
  ipra_congr (term f (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair _ _,(congrFst rest).eqTrans (fst_pair P k),(congrSnd rest).eqTrans (snd_pair P k),.eqRefl j,.eqRefl d]
    using [subst_term]

private theorem trace_row (f : PTm 2) (p P k j : PTm n) :
    Γ ⊢[PRAAx] row (matrix f) j (succ P) (data p P k) ≐
      natScale (ap2 (sumF (divisorBody f)) (succ P) (pairT P (succ j))) (sample p P k j) := by
  let r := sample p P k j
  let N := succ P
  let x := pairT P (succ j)
  let A := ap2 (sumF (divisorBody f)) N x
  let lift := GaussianRationalNaturalSum.lift (divisorBody f)
  have cast := GaussianRationalNaturalSum.count (Γ := Γ) (divisorBody f) N x
  refine Prf.eqTrans ?_ ((qmul_congr cast (.eqRefl r)).eqTrans (natScale_as_product A r).eqSymm)
  show Γ ⊢[PRAAx] row (matrix f) j N (data p P k) ≐ qmul (sum lift N x) r
  ipra_qsum_congr [_hi] using [N,x,r,subst_data,subst_sample]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (S P)) :: Γ.map Fm.shift
  refine (matrix_at f (S p) (S P) (S k) (S j) i).eqTrans ?_
  change Δ ⊢[PRAAx] term f (S p) (S P) (S k) (S j) i ≐
    qmul (inst2 lift i (pairT (S P) (succ (S j)))) (sample (S p) (S P) (S k) (S j))
  rw [show inst2 lift i (pairT (S P) (succ (S j))) =
    naturalPoint (inst2 (divisorBody f) i (pairT (S P) (succ (S j)))) from GaussianRationalNaturalSum.lift_at _ _ _]
  exact natScale_as_product _ _

private theorem row_identity (p P k j : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] qadd (inst2 unitBody j (data p P k)) (row (matrix negativeMobius) j (succ P) (data p P k)) ≐
      row (matrix positiveMobius) j (succ P) (data p P k) := by
  let u := eqb (gcd (succ j) P) one
  let T := sample p P k j
  let v := ap2 (sumF (divisorBody negativeMobius)) (succ P) (pairT P (succ j))
  let w := ap2 (sumF (divisorBody positiveMobius)) (succ P) (pairT P (succ j))
  have sizes : Γ ⊢[PRAAx] w ≐ v+u := mask_expansion P (succ j) hP (Common.one_le_succ j)
  have pair : Γ ⊢[PRAAx] qadd (inst2 unitBody j (data p P k)) (row (matrix negativeMobius) j (succ P) (data p P k)) ≐
      qadd (natScale v T) (natScale u T) :=
    (qadd_congr (unit_at p P k j) (trace_row negativeMobius p P k j)).eqTrans
      (qadd_commutative (natScale u T) (natScale v T))
  exact pair.eqTrans ((natScale_add v u T).eqSymm.eqTrans
    ((natScale_congr sizes.eqSymm (.eqRefl _)).eqTrans (trace_row positiveMobius p P k j).eqSymm))

/-- The root sum over the actual unit residues is the difference of
the two Möbius-weighted divisor folds. -/
theorem divisor_expansion (p P k : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    let x := data p P k
    Γ ⊢[PRAAx] trace p P k ≐
      qsub (columnFirst (matrix positiveMobius) P (succ P) x) (columnFirst (matrix negativeMobius) P (succ P) x) := by
  intro x
  let plus := matrix positiveMobius
  let minus := matrix negativeMobius
  have rowForm : Γ ⊢[PRAAx] qadd (trace p P k) (rowFirst minus P (succ P) x) ≐ rowFirst plus P (succ P) x := by
    ipra_qsum_congr [_hi] with [hP] using [trace,x,plus,minus,subst_data,one]
    exact row_identity (Syn.shift p) (Syn.shift P) (Syn.shift k) (var 0) hP
  have colForm : Γ ⊢[PRAAx] qadd (trace p P k) (columnFirst minus P (succ P) x) ≐
      columnFirst plus P (succ P) x :=
    (qadd_congr (.eqRefl (trace p P k)) (GaussianRationalFubini.fubini minus P (succ P) x).eqSymm).eqTrans
      (rowForm.eqTrans (GaussianRationalFubini.fubini plus P (succ P) x))
  exact (qadd_sub_cancel (columnFirst minus P (succ P) x) (trace p P k) (sum_canonical _ _ _)).eqSymm.eqTrans
    (qsub_congr ((qadd_commutative _ _).eqTrans colForm) (.eqRefl _))

#print axioms divisor_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanMobius
