import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameRestriction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxTranslatedDigit

/-! # Restricting a single family of polynomial frames

A test at a finer modulus includes at least the primes needed
at a divisor. Keep all matrix parameters fixed, including the
precision used to evaluate the local diagonal entries. -/

set_option autoImplicit false
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameArgs diagonalArgs frameTests subst_frameTests frame_tests_trivial frame_tests_restrict
   adjoint orderField targetField sourceField)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open Primes (prime)
open ModularArithmetic.PrimePowerCRT (primePart part_positive part_dvd_of_dvd subst_primePart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem frame_parts_restrict (R A B D : QBody) (e f : ZT n) (T P U V x K d : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hd : Γ ⊢[PRAAx] dvd d K)
    (g : Γ ⊢[PRAAx] frameParts R A B D e f T P U V x K) :
    Γ ⊢[PRAAx] frameParts R A B D e f T P U V x d := by
  unfold frameParts
  ipra_enter [hl,hp] with [hk,hd] using [dvd,rem,subst_ap2,subst_primePart]
  have leK := dvd_le_of_pos hd (Common.pos_of_one_le hk)
  have h := Order.lt_succ_of_le (le_trans (Order.le_of_lt_succ hl) leK)
  exact frame_tests_restrict R A B D _ _ _ _ _ _ _ _ _ _ (part_positive _ _ hp)
    (part_dvd_of_dvd _ _ _ hp hk hd) ((g.allOpen.wk2.impE h).impE hp)

/-- Tests outside the prime factors of K compare residues modulo one. -/
def frameFactors (R A B D : QBody) (e f : ZT n) (T P U V x K : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶ dvd (var 0) (Syn.shift K) ⟶
    frameTests R A B D (liftZ e) (liftZ f) (Syn.shift T) (Syn.shift P) (Syn.shift U)
      (Syn.shift V) (Syn.shift x) (primePart (var 0) (Syn.shift K)) (var 0))

ipra_subst frameFactors [Fermat.subst_prime,dvd,rem,subst_ap2,subst_frameTests,
  subst_primePart,liftZ,ZT.subst_up_shift]

theorem frame_parts_of_factors (R A B D : QBody) (e f : ZT n) (T P U V x K : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (h : Γ ⊢[PRAAx] frameFactors R A B D e f T P U V x K) :
    Γ ⊢[PRAAx] frameParts R A B D e f T P U V x K := by
  unfold frameParts
  ipra_enter [hl,hp] with [hk] using [subst_primePart]
  ipra_scope p sh Δ
  ipra_cases (eq_or_ne (rem (sh K) p) zero) as [yes,no] with [hl,hp,hk]
  · exact ((h.allOpen.wk2.wk.impE hl).impE hp).impE yes
  · have e0 := ValuationMul.val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le hk) no
    exact frame_tests_trivial R A B D _ _ _ _ _ _ _ _ p
      ((congrAp2 powF e0 (.eqRefl p)).eqTrans (pw_zero p))

def unitaryFactors (X Y : QBody) (T P U V a L H K x : PTm n) :=
  frameFactors X (adjoint X orderField targetField) Y (adjoint Y orderField sourceField)
    (ZT.ofNat L*ZT.ofNat L) (ZT.ofNat H*ZT.ofNat H) T P U V (translatedFrame T P U V a K x) K

ipra_subst unitaryFactors [subst_frameFactors,translatedFrame,frameArgs,diagonalArgs,
  subst_pairT,ZT.subst_mul,ZT.subst_ofNat]

theorem unitary_of_factors (X Y : QBody) (T P U V a L H K x : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (u : Γ ⊢[PRAAx] unitaryFactors X Y T P U V a L H K x) :
    Γ ⊢[PRAAx] translatedUnitary X Y T P U V a L H K x :=
  frame_parts_of_factors _ _ _ _ _ _ _ _ _ _ _ K hk u

theorem digit_modulus_positive (P C m : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one C) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le one (digitModulus P C m) := by
  have h := Common.one_le_mul C P hc hp
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _ h h) hm

theorem signed_gram_restrict (A G : QBody) (w : ZB) (M L N P T C u g z m d : PTm n)
    (hk : Γ ⊢[PRAAx] le one (digitModulus P C m)) (hd : Γ ⊢[PRAAx] dvd d m)
    (r : Γ ⊢[PRAAx] signedGram A G w M L N P T C u g z m) :
    Γ ⊢[PRAAx] signedGram A G w M L N P T C u g z d :=
  QBody.scaled_congr_restrict _ _ _ _ _ _ _ _ hk (dvd_mul_pair (dvd_refl _) hd) r

#print axioms subst_frameFactors
#print axioms subst_unitaryFactors
#print axioms frame_parts_restrict
#print axioms frame_parts_of_factors
#print axioms unitary_of_factors
#print axioms digit_modulus_positive
#print axioms signed_gram_restrict

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
