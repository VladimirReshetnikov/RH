import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelSplitForm
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelWindowNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.PrimeReading

/-! Compile and check the reduced-form row at every live prime
window, using the original split-root and bounded Gauss reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelComputedRows

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.TupleRecursion (prj subst_prj)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (rt one_lt_four)
open PrincipalLevelReductionStep (State valid reduced)
open PrincipalLevelReductionCode (unpack)
open PrincipalLevelReduction (reducePrime reduce_prime_correct subst_reducePrime)
open PrincipalLevelSplitRoot (formConstant splitCoordinate split_coordinate_spec negativeRoot rem_one_of_conductor)
open PrincipalLevelSplitForm (field_constant_positive)
open PrincipalLevelWindowNorm (stateAt reducedRows)
open PrimeRemainderPrincipalPrimeWindows (windowRow windowRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_constant {k : ℕ} (σ : Fin n → PTm k) (d : PTm n) :
    Syn.subst σ (formConstant d) = formConstant (Syn.subst σ d) := by
  simp only [formConstant,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

private theorem subst_coordinate {k : ℕ} (σ : Fin n → PTm k) (d p : PTm n) :
    Syn.subst σ (splitCoordinate d p) = splitCoordinate (Syn.subst σ d) (Syn.subst σ p) := by
  let d' := Syn.subst σ d
  let p' := Syn.subst σ p
  let z := negativeRoot d p
  let z' := negativeRoot d' p'
  have root : Syn.subst σ z = z' := by
    simp only [z,z',d',p',negativeRoot,rt,wit,subst_ap2,subst_pairT,PTm.subst_mul,PTm.subst_pred]
  change Syn.subst σ (half (z+monus one (par z)*p)) = half (z'+monus one (par z')*p')
  simp only [subst_ap1,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,root,p']

private def fields (f : Fin 11 → PTm n) : State n :=
  ⟨f 0, ⟨⟨f 1,f 2⟩, ⟨f 3,f 4⟩, ⟨f 5,f 6⟩⟩, ⟨f 7,f 8⟩, ⟨f 9,f 10⟩⟩

private theorem at_unpack (w : PTm 2) (i x : PTm n) :
    stateAt (unpack w) i x = unpack (inst2 w i x) := by
  change fields (fun j => Syn.subst ![i,x] (prj j (sndT w))) =
    fields (fun j => prj j (sndT (inst2 w i x)))
  simp only [inst2,subst_prj,subst_sndT]

/-- The literal primitive-recursive reduced state at each
principal-prime row. The discriminant is the same at every row. -/
def computedRows (p : PTm 2) (d : PTm 1) : State 2 :=
  let A : PTm 2 := Syn.subst (fun _ => var 1) d
  unpack (reducePrime (formConstant A) p (splitCoordinate A p))

private theorem computed_state_at (p : PTm 2) (d : PTm 1) (i x : PTm n) :
    stateAt (computedRows p d) i x =
      unpack (reducePrime (formConstant (inst1 d x)) (inst2 p i x) (splitCoordinate (inst1 d x) (inst2 p i x))) := by
  have unary : Syn.subst ![i,x] (Syn.subst (fun _ => var 1) d) = inst1 d x := by
    unfold inst1
    rw [Syn.subst_subst]
    congr 1
    funext j
    fin_cases j
    simp
  simp only [computedRows,at_unpack,inst2,subst_reducePrime,subst_constant,subst_coordinate,unary]

private theorem shift_unary (d : PTm 1) (x : PTm n) :
    Syn.shift (inst1 d x) = inst1 d (Syn.shift x) := by
  unfold Syn.shift inst1
  rw [Syn.subst_subst]
  congr 1
  funext j
  fin_cases j
  rfl

private theorem shift_rem (a b : PTm n) : Syn.shift (rem a b) = rem (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift,subst_ap2]

private theorem shift_num (a : ℕ) : Syn.shift (num a : PTm n) = num a := by
  simp only [Syn.shift,PTm.subst_num]

/-- Every prime row in the original window supplies the full valid
and reduced state for cofinal principal norm selection. -/
theorem computed_reduced_rows (p : PTm 2) (d : PTm 1) (x Q b W h : PTm n)
    (hd : Γ ⊢[PRAAx] prime (inst1 d x))
    (dCong : Γ ⊢[PRAAx] rem (inst1 d x) (num 8) ≐ num 7)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (divides : Γ ⊢[PRAAx] dvd ((two*two)*inst1 d x) Q)
    (rows : Γ ⊢[PRAAx] windowRows p x Q b W h) :
    Γ ⊢[PRAAx] reducedRows p (computedRows p d) x (inst1 (formConstant d) x) h := by
  unfold reducedRows
  refine .allI (.impI ?_)
  let j : PTm (n+1) := var 0
  let y := Syn.shift x
  let d₀ := inst1 d y
  let Q₀ := Syn.shift Q
  let p₀ := inst2 p j y
  let Δ := le j (Syn.shift h) :: Γ.map Fm.shift
  have row : Δ ⊢[PRAAx] windowRow p₀ Q₀ (Syn.shift b) (Syn.shift W) j :=
    rows.allOpen.wk.impE Prf.hyp0
  have dPrime : Γ.map Fm.shift ⊢[PRAAx] prime d₀ := by
    simpa only [d₀,y,shift_unary] using LeanProofs.IPRA.AnalyticNumberTheory.Fermat.prime_shift hd
  have dResidue : Γ.map Fm.shift ⊢[PRAAx] rem d₀ (num 8) ≐ num 7 := by
    simpa only [d₀,y,shift_rem,shift_num,shift_unary] using Order.shift_eq dCong
  have big : Δ ⊢[PRAAx] le two ((two*two)*d₀) :=
    le_trans one_lt_four (le_congr (Common.mul_one_right (two*two)) (.eqRefl _)
      (mul_le_mul_left (two*two) (le_trans Common.one_le_two dPrime.wk.andE₁)))
  have fac : Γ.map Fm.shift ⊢[PRAAx] dvd ((two*two)*d₀) Q₀ := by
    have mShift : Syn.shift ((two*two)*inst1 d x) = (two*two)*d₀ := by
      have e : Syn.shift ((two*two)*inst1 d x) = (two*two)*Syn.shift (inst1 d x) := by
        simp only [Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
      exact e.trans (congrArg ((two*two)*·) (shift_unary d x))
    have zeroShift : Syn.shift (zero : PTm n) = zero := by simp only [Syn.shift,PTm.subst_zero]
    simpa only [dvd,shift_rem,mShift,zeroShift,Q₀] using Order.shift_eq divides
  have pPrime := prime_of_test row.andE₁
  have pResidue : Δ ⊢[PRAAx] rem p₀ ((two*two)*d₀) ≐ one :=
    rem_one_of_conductor p₀ Q₀ ((two*two)*d₀) (Common.pos_of_one_le (Order.shift_one_le hQ).wk)
      big fac.wk row.andE₂.andE₁
  have spec := split_coordinate_spec d₀ p₀ dPrime.wk pPrime dResidue.wk pResidue
  have data := reduce_prime_correct (formConstant d₀) p₀ (splitCoordinate d₀ p₀)
    (field_constant_positive d₀ dResidue.wk) (le_trans Common.one_le_two pPrime.andE₁) spec.andE₂.andE₂
  have const : Syn.shift (inst1 (formConstant d) x) = formConstant d₀ := by
    rw [shift_unary]
    exact subst_constant _ d
  rw [const,computed_state_at]
  exact data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelComputedRows
