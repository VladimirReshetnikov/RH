import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.PrimitiveScaling

/-! Computed roots for the split principal primes and computed
Gaussian coordinates for the final level. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelSplitRoot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (gcd_pos_right)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (gcd_remainder_left)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit ex_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open LeanProofs.IPRA.Foundations.PrimitiveScaling (gcd_congr')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_self' eq_one_of_dvd_one gauss)
open LeanProofs.IPRA.DiophantineNumberTheory.FermatTwoSquares (Aw Bw rt mod4_parities fermat_witness one_lt_four)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB sq_search_no_root)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocity (premises sign_eq)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticReciprocityGoal (signBit assumptions assemble)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticSupplements (root_of_sign minus_one_law)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two
private abbrev eight : PTm n := num 8

private theorem four_pos : Γ ⊢[PRAAx] (four : PTm n) ≐ succ (pred four) :=
  Common.pos_of_one_le (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two)

private theorem eight_pos : Γ ⊢[PRAAx] (eight : PTm n) ≐ succ (pred eight) :=
  Common.succ_pos (num 7)

private theorem rem_of_eq {x y M : PTm n} (eq : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] rem x M ≐ rem y M :=
  congrAp2 remF eq (.eqRefl M)

/-- The residue one persists on any divisor of the original
conductor that is larger than one. -/
theorem rem_one_of_conductor (p M q : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hq : Γ ⊢[PRAAx] le two q)
    (divides : Γ ⊢[PRAAx] dvd q M) (congruent : Γ ⊢[PRAAx] rem p M ≐ one) :
    Γ ⊢[PRAAx] rem p q ≐ one := by
  have qPos := Common.pos_of_two_le hq
  have down := Division.rem_rem_of_mul (x := p) qPos hM (eq_of_dvd' qPos divides)
  exact down.eqSymm.eqTrans ((rem_of_eq congruent).eqTrans (rem_small qPos hq))

private theorem principal_congruences (d p : PTm n)
    (hd : Γ ⊢[PRAAx] le two d) (hpCong : Γ ⊢[PRAAx] rem p (four*d) ≐ one) :
    Γ ⊢[PRAAx] rem p d ≐ one ⋏ rem p four ≐ one := by
  have hD := Common.pos_of_two_le hd
  have hMod : Γ ⊢[PRAAx] four*d ≐ succ (pred (four*d)) :=
    Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_of_pos four_pos) (le_of_lt hd))
  exact .andI (rem_one_of_conductor p (four*d) d hMod hd (dvd_of_eq' hD (mul_comm _ _)) hpCong)
    (rem_one_of_conductor p (four*d) four hMod one_lt_four (dvd_of_eq' four_pos (.eqRefl _)) hpCong)

private theorem discriminant_odd (d : PTm n) (h : Γ ⊢[PRAAx] rem d eight ≐ num 7) :
    Γ ⊢[PRAAx] par d ≐ one := by
  have split := (LeanProofs.IPRA.div_mod_at (Γ := Γ) (x := d) eight_pos).andE₁
  have e : Γ ⊢[PRAAx] d ≐ two*(four*quo d eight+num 3)+one := by
    ipra_lc natEq split + natEq h
  exact (congrAp1 parF e).eqTrans (par_double_succ _)

/-- The field constant ((d+1)/4) in the original integral basis. -/
def formConstant (d : PTm n) : PTm n := quo (d+one) four

theorem form_constant_eq (d : PTm n) (h : Γ ⊢[PRAAx] rem d eight ≐ num 7) :
    Γ ⊢[PRAAx] d+one ≐ four*formConstant d := by
  let c := two*quo d eight+two
  have split := (LeanProofs.IPRA.div_mod_at (Γ := Γ) (x := d) eight_pos).andE₁
  have exactDiv : Γ ⊢[PRAAx] d+one ≐ four*c := by
    dsimp only [c]
    ipra_lc natEq split + natEq h
  exact exactDiv.eqTrans (congrMul (.eqRefl four) (Division.quo_eq_mul four_pos exactDiv).eqSymm)

private theorem sign_of_square (p a x : PTm n)
    (hx : Γ ⊢[PRAAx] lt x p) (root : Γ ⊢[PRAAx] rem (x*x) p ≐ rem a p) :
    Γ ⊢[PRAAx] signBit p a ≐ zero := by
  refine .orE (ex_cases sqB p (pairT p a)) ?_ ?_
  · exact .botE _ (.impE (sq_search_no_root Prf.hyp0 hx.wk) root.wk)
  · exact (sign_eq p a).eqTrans ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_self one))

private theorem sign_from_even (p a : PTm n) (h : Γ ⊢[PRAAx] par (signBit p a) ≐ zero) :
    Γ ⊢[PRAAx] signBit p a ≐ zero := by
  refine .orE (ex_cases sqB p (pairT p a)) ?_ ?_
  · let Δ := (LeanProofs.IPRA.Foundations.BoundedReflection.exB sqB p (pairT p a) ≐ zero) :: Γ
    have signOne : Δ ⊢[PRAAx] signBit p a ≐ one :=
      (sign_eq p a).eqTrans ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero one))
    have parityOne : Δ ⊢[PRAAx] par (one : PTm n) ≐ one :=
      (par_succ zero).eqTrans ((congrMonus (.eqRefl one) par_zero).eqTrans (monus_zero one))
    exact one_ne_zero _ (parityOne.eqSymm.eqTrans ((congrAp1 parF signOne).eqSymm.eqTrans h.wk))
  · exact (sign_eq p a).eqTrans ((congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_self one))

/-- Quadratic reciprocity at the two principal congruences yields
the positive discriminant as a square modulo the principal prime. -/
theorem discriminant_sign (d p : PTm n) (hd : Γ ⊢[PRAAx] prime d) (hp : Γ ⊢[PRAAx] prime p)
    (dCong : Γ ⊢[PRAAx] rem d eight ≐ num 7)
    (pCong : Γ ⊢[PRAAx] rem p (four*d) ≐ one) :
    Γ ⊢[PRAAx] signBit p d ≐ zero := by
  have dPos := Common.pos_of_two_le hd.andE₁
  have split := principal_congruences d p hd.andE₁ pCong
  have pParity := mod4_parities split.andE₂
  have dOdd := discriminant_odd d dCong
  have neq : Γ ⊢[PRAAx] neg (p ≐ d) := by
    refine .impI (succ_ne_zero (a := zero) ?_)
    exact split.andE₁.wk.eqSymm.eqTrans ((rem_of_eq (M := d) Prf.hyp0).eqTrans (dvd_self' dPos).wk)
  have hA : Γ ⊢[PRAAx] assumptions p d :=
    .andI hp (.andI hd (.andI pParity.andE₁ (.andI dOdd neq)))
  obtain ⟨hE, dE, hR⟩ := premises hA
  have law := assemble p d hE dE hR
  have dSign : Γ ⊢[PRAAx] signBit d p ≐ zero :=
    sign_of_square d p one hd.andE₁
      (((rem_of_eq (one_mul one)).eqTrans (rem_small dPos hd.andE₁)).eqTrans split.andE₁.eqSymm)
  have read : Γ ⊢[PRAAx] half p*half d ≐ two*(half (half p)*half d) := by
    ipra_lc 𝔞 (half d) * natEq (even_of pParity.andE₂)
  have rhs := (congrAp1 parF read).eqTrans (par_double _)
  have remove : Γ ⊢[PRAAx] signBit p d+signBit d p ≐ signBit p d :=
    (congrAdd (.eqRefl _) dSign).eqTrans (add_zero _)
  exact sign_from_even p d ((congrAp1 parF remove).eqSymm.eqTrans (law.eqTrans rhs))

/-- Multiply the two computed square roots, reducing into the
literal principal residue range. -/
def negativeRoot (d p : PTm n) : PTm n :=
  rem (wit sqB p (pairT p d)*rt p) p

theorem negative_root_spec (d p : PTm n) (hd : Γ ⊢[PRAAx] prime d) (hp : Γ ⊢[PRAAx] prime p)
    (dCong : Γ ⊢[PRAAx] rem d eight ≐ num 7)
    (pCong : Γ ⊢[PRAAx] rem p (four*d) ≐ one) :
    let z := negativeRoot d p
    Γ ⊢[PRAAx] lt z p ⋏ dvd p (z*z+d) := by
  intro z
  let a := wit sqB p (pairT p d)
  let b := rt p
  have pPos := Common.pos_of_two_le hp.andE₁
  have sharp := root_of_sign (discriminant_sign d p hd hp dCong pCong)
  have parity := mod4_parities (principal_congruences d p hd.andE₁ pCong).andE₂
  have minus := root_of_sign ((minus_one_law hp parity.andE₁).eqTrans parity.andE₂)
  have reduction : Γ ⊢[PRAAx] rem z p ≐ rem (a*b) p := Division.rem_idempotent pPos
  have prodSq : Γ ⊢[PRAAx] (a*b)*(a*b) ≐ (a*a)*(b*b) := by ipra_ring
  have residue : Γ ⊢[PRAAx] rem (z*z) p ≐ rem (d*pred p) p :=
    (rem_mul_congr_both pPos reduction reduction).eqTrans
      ((rem_of_eq prodSq).eqTrans (rem_mul_congr_both pPos sharp.andE₂ minus.andE₂))
  have multiple : Γ ⊢[PRAAx] d*pred p+d ≐ p*d := by
    ipra_lc -𝔞 d * natEq pPos
  have div : Γ ⊢[PRAAx] dvd p (d*pred p+d) := dvd_of_eq' pPos multiple
  exact .andI (LeanProofs.IPRA.div_mod_at (x := a*b) pPos).andE₂
    ((rem_add_congr pPos residue (.eqRefl (rem d p))).eqTrans div)

private def oddLift (p z : PTm n) : PTm n := z+monus one (par z)*p

/-- The computed odd lift is (2m+1). -/
def splitCoordinate (d p : PTm n) : PTm n := half (oddLift p (negativeRoot d p))

private theorem par_oddLift (p z : PTm n) (odd : Γ ⊢[PRAAx] par p ≐ one) :
    Γ ⊢[PRAAx] par (oddLift p z) ≐ one := by
  refine .orE (par_cases z) ?_ ?_
  · let Δ := (par z ≐ zero) :: Γ
    have hz : Δ ⊢[PRAAx] par z ≐ zero := Prf.hyp0
    have sel := (congrMonus (.eqRefl one) hz).eqTrans (monus_zero one)
    have lift : Δ ⊢[PRAAx] oddLift p z ≐ z+p :=
      congrAdd (.eqRefl z) ((congrMul sel (.eqRefl p)).eqTrans (one_mul p))
    have inner : Δ ⊢[PRAAx] par z+par p ≐ one :=
      (congrAdd hz odd.wk).eqTrans (zero_add one)
    have parOne : Δ ⊢[PRAAx] par (one : PTm n) ≐ one :=
      (par_succ zero).eqTrans ((congrMonus (.eqRefl one) par_zero).eqTrans (monus_zero one))
    exact (congrAp1 parF lift).eqTrans ((par_add z p).eqTrans ((congrAp1 parF inner).eqTrans parOne))
  · let Δ := (par z ≐ one) :: Γ
    have hz : Δ ⊢[PRAAx] par z ≐ one := Prf.hyp0
    have sel := (congrMonus (.eqRefl one) hz).eqTrans (monus_self one)
    have lift : Δ ⊢[PRAAx] oddLift p z ≐ z :=
      (congrAdd (.eqRefl z) ((congrMul sel (.eqRefl p)).eqTrans (zero_mul p))).eqTrans (add_zero z)
    exact (congrAp1 parF lift).eqTrans hz

private theorem coprime_four (p : PTm n) (h : Γ ⊢[PRAAx] rem p four ≐ one) :
    Γ ⊢[PRAAx] gcd p four ≐ one := by
  have posG : Γ ⊢[PRAAx] gcd one four ≐ succ (pred (gcd one four)) := gcd_pos_right four_pos
  exact (gcd_remainder_left four_pos p).eqSymm.eqTrans
    ((gcd_congr' h (.eqRefl four)).eqTrans (eq_one_of_dvd_one posG (gcd_dvd_at posG).andE₁))

/-- The bounded computed coordinate provides the initial split
principal form at the original field discriminant. -/
theorem split_coordinate_spec (d p : PTm n) (hd : Γ ⊢[PRAAx] prime d) (hp : Γ ⊢[PRAAx] prime p)
    (dCong : Γ ⊢[PRAAx] rem d eight ≐ num 7)
    (pCong : Γ ⊢[PRAAx] rem p (four*d) ≐ one) :
    let D := formConstant d
    let m := splitCoordinate d p
    Γ ⊢[PRAAx] (d+one ≐ four*D) ⋏ lt m p ⋏ dvd p (D+m*(m+one)) := by
  intro D m
  let z := negativeRoot d p
  let y := oddLift p z
  have constant := form_constant_eq d dCong
  have pPos := Common.pos_of_two_le hp.andE₁
  have pFour := (principal_congruences d p hd.andE₁ pCong).andE₂
  have exactOdd : Γ ⊢[PRAAx] y ≐ two*m+one := odd_of (par_oddLift p z (mod4_parities pFour).andE₁)
  have root := negative_root_spec d p hd hp dCong pCong
  have high : Γ ⊢[PRAAx] lt y (p+p) := by
    have term : Γ ⊢[PRAAx] le (monus one (par z)*p) p :=
      le_congr (.eqRefl _) (one_mul p) (mul_le_mul_right p (Common.monus_le_self _ _))
    have adjust : Γ ⊢[PRAAx] succ y ≐ succ z+monus one (par z)*p := by
      unfold y oddLift
      ipra_ring
    exact le_congr adjust.eqSymm (.eqRefl _) (add_le_add₂ root.andE₁ term)
  have mSmall : Γ ⊢[PRAAx] lt m p := by
    refine .orE (lt_or_le m p) Prf.hyp0 ?_
    have two_bound := mul_le_mul_left (two : PTm n) (Prf.hyp0 (Γ := Γ) (φ := le p m))
    have contradiction : le p m :: Γ ⊢[PRAAx] le (p+p) y := by
      have twice : le p m :: Γ ⊢[PRAAx] two*p ≐ p+p := by ipra_ring
      exact le_congr twice exactOdd.wk.eqSymm (le_trans two_bound (le_add_right _ one))
    exact le_lt_absurd _ contradiction high.wk
  have r : Γ ⊢[PRAAx] rem y p ≐ rem z p :=
    (rem_of_eq (congrAdd (.eqRefl z) (mul_comm _ _))).eqTrans
      (LeanProofs.IPRA.Division.div_mod_add_mul (x := z) (k := monus one (par z)) pPos).andE₂
  have divides : Γ ⊢[PRAAx] dvd p (y*y+d) :=
    (rem_add_congr pPos (rem_mul_congr_both pPos r r) (.eqRefl (rem d p))).eqTrans root.andE₂
  have cleared : Γ ⊢[PRAAx] y*y+d ≐ four*(D+m*(m+one)) := by
    ipra_lc (𝔞 y + 𝔞 (two : PTm n)*𝔞 m + 1) * natEq exactOdd + natEq constant
  exact .andI constant (.andI mSmall (gauss pPos (coprime_four p pFour) (dvd_congr cleared divides)))

/-- The two natural coordinates of the original level element
(eta=a+bi). -/
def betaReal (p : PTm n) : PTm n := Aw p

def betaImag (p : PTm n) : PTm n := Bw p

theorem beta_coordinates (p Q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (fourDiv : Γ ⊢[PRAAx] dvd four Q)
    (h : Γ ⊢[PRAAx] rem p Q ≐ one) :
    Γ ⊢[PRAAx] betaReal p*betaReal p+betaImag p*betaImag p ≐ p :=
  fermat_witness hp (.orI₂ (rem_one_of_conductor p Q four hQ one_lt_four fourDiv h))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalLevelSplitRoot
