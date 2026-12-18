import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectCRT
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeMarkBound

/-! # Reduction of the matrix stabilizer to a divisor of the level

Reduction of a rectangular key acts on the individual signed
numerators. The inverse candidate computed at the original level
still gives a two-sided inverse at the smaller modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalPrimeDivisibility (pairRepresentative)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M p a t h k i G J Z X Y : PTm n}

theorem digit_reduced (x : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le one p) (level : Γ ⊢[PRAAx] M ≐ p*k) :
    Γ ⊢[PRAAx] rem (digit M x) p ≐ digit p x := by
  let z := fstT x
  have balance : Γ ⊢[PRAAx] pairRepresentative M z+p*sndT z ≐
      pairRepresentative p z+p*(k*sndT z) := by
    unfold pairRepresentative
    ipra_lc Groth.ι (Q.mk Γ (sndT z)) *
      (natEq level - natEq (eq_add_of_le hm) + natEq (eq_add_of_le hp))
  have pos := Common.pos_of_one_le hp
  exact (Division.rem_rem_of_mul pos (Common.pos_of_one_le hm) level).eqTrans
    ((Division.div_mod_add_mul pos).andE₂.eqSymm.eqTrans
      ((congrAp2 remF balance (.eqRefl _)).eqTrans (Division.div_mod_add_mul pos).andE₂))

theorem rectKey_reduced (hm : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le one p)
    (level : Γ ⊢[PRAAx] M ≐ p*k) (eq : Γ ⊢[PRAAx] rectKey X a t M ≐ rectKey Y a t M) :
    Γ ⊢[PRAAx] rectKey X a t p ≐ rectKey Y a t p := by
  refine eq_of_readDigit hp (rectKey_lt _ _ _ hp) (rectKey_lt _ _ _ hp) ?_
  unfold sameDigits
  ipra_enter [hi,hj] with [hm,hp,level,eq] using [subst_readDigit,subst_rectKey]
  have d := rectKey_entry hm eq hi hj
  exact (readDigit_key _ hp hi hj).eqTrans ((digit_reduced _ hm hp level).eqSymm.eqTrans
    ((congrAp2 remF d (.eqRefl _)).eqTrans ((digit_reduced _ hm hp level).eqTrans
      (readDigit_key _ hp hi hj).eqSymm)))

theorem stabilizes_reduced (hm : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le one p)
    (level : Γ ⊢[PRAAx] M ≐ p*k) (ix : Γ ⊢[PRAAx] integerMatrix X a)
    (ok : Γ ⊢[PRAAx] stabilizes G J Z X M a t h) :
    Γ ⊢[PRAAx] stabilizes G J Z X p a t h := by
  have inv := inverseCandidate_integer (Γ := Γ) X M a
  have unit := inverse_of_twoSided hp ix inv (.andI (rectKey_reduced hm hp level ok.andE₁.andE₁)
    (rectKey_reduced hm hp level ok.andE₁.andE₂))
  exact .andI unit (.andI (rectKey_reduced hm hp level ok.andE₂.andE₁)
    (.andI (rectKey_reduced hm hp level ok.andE₂.andE₂.andE₁)
      (rectKey_reduced hm hp level ok.andE₂.andE₂.andE₂)))

theorem stabilizes_of_member (ok : Γ ⊢[PRAAx] neg (inst2 memberProgram i
    (frameContext G J Z M a t h) ≐ zero)) :
    Γ ⊢[PRAAx] stabilizes G J Z (readRect M a a i) M a t h := by
  ipra_rw [memberProgram_at] at ok
  exact (stabilizerBit_iff _ _ _ _ _ _ _ _).andE₁.impE ok

theorem stabilizes_reduction (hm : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le one p)
    (level : Γ ⊢[PRAAx] M ≐ p*k) (frame : Γ ⊢[PRAAx] integralFrame G J Z a t h)
    (ok : Γ ⊢[PRAAx] neg (inst2 memberProgram i (frameContext G J Z M a t h) ≐ zero)) :
    Γ ⊢[PRAAx] stabilizes G J Z (readRect p a a (reduceKey M a a p i)) p a t h := by
  have ix := readRect_integer (Γ := Γ) M a a i
  exact (stabilizes_read hp frame ix).andE₂.impE
    (stabilizes_reduced hm hp level ix (stabilizes_of_member ok))

#print axioms rectKey_reduced
#print axioms stabilizes_reduction

end LeanProofs.IPRA.Analysis.RationalLatticeBox
