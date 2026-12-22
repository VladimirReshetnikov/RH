import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiSquarefreePeel
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.StrongInduction

/-!
# Multiplication in the numerator of a squarefree Jacobi character
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiNumeratorProduct

open_ipra
open JacobiCharacter (positive negative prime_parts denominator_product one_parts)
open JacobiSquarefreePeel (squarefree peel cofactor)
open Primes (lpf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev posProduct (m x y : PTm n) : PTm n := positive m x*positive m y+negative m x*negative m y
private abbrev negProduct (m x y : PTm n) : PTm n := positive m x*negative m y+negative m x*positive m y

/-- The two sign laws for multiplication in the numerator. -/
abbrev productLaw (m x y : PTm n) : Fm PTm n :=
  (positive m (x*y) ≐ posProduct m x y) ⋏ (negative m (x*y) ≐ negProduct m x y)
/-- Read the prime numerator product at arbitrary natural arguments. -/
theorem law_at_prime (p x y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (odd : Γ ⊢[PRAAx] par p ≐ one) : Γ ⊢[PRAAx] productLaw p x y := by
  let a := rem x p
  let b := rem y p
  let c := rem (a*b) p
  have pos := Common.pos_of_two_le hp.andE₁
  have ha := Multiplicative.rem_lt' pos x
  have hb := Multiplicative.rem_lt' pos y
  have reduced : Γ ⊢[PRAAx] rem (x*y) p ≐ rem (a*b) p :=
    DiophantineNumberTheory.ModularCertificate.rem_mul_congr2 pos
      (Division.rem_idempotent pos).eqSymm (Division.rem_idempotent pos).eqSymm
  have lhs := JacobiCharacter.congr_argument pos (reduced.eqTrans (Division.rem_idempotent pos).eqSymm)
  have pa := JacobiCharacter.remainder_parts p x pos
  have pb := JacobiCharacter.remainder_parts p y pos
  have A := prime_parts p a hp
  have B := prime_parts p b hp
  have C := prime_parts p c hp
  have lp := lhs.andE₁.eqTrans C.andE₁
  have ln := lhs.andE₂.eqTrans C.andE₂
  have xp := pa.andE₁.eqSymm.eqTrans A.andE₁
  have xn := pa.andE₂.eqSymm.eqTrans A.andE₂
  have yp := pb.andE₁.eqSymm.eqTrans B.andE₁
  have yn := pb.andE₂.eqSymm.eqTrans B.andE₂
  have P : Γ ⊢[PRAAx] inst2 quadP c p ≐ inst2 quadP a p*inst2 quadP b p+inst2 quadM a p*inst2 quadM b p := by
    ipra_elims (quad_mulP hp odd) at [a,b] with [ha,hb]
  have M : Γ ⊢[PRAAx] inst2 quadM c p ≐ inst2 quadP a p*inst2 quadM b p+inst2 quadM a p*inst2 quadP b p := by
    ipra_elims (quad_mulM hp odd) at [a,b] with [ha,hb]
  exact .andI (lp.eqTrans (P.eqTrans (congrAdd (congrMul xp yp) (congrMul xn yn)).eqSymm))
    (ln.eqTrans (M.eqTrans (congrAdd (congrMul xp yn) (congrMul xn yp)).eqSymm))

private theorem law_at_one (x y : PTm n) : Γ ⊢[PRAAx] productLaw one x y := by
  have a := one_parts (Γ := Γ) x
  have b := one_parts (Γ := Γ) y
  have c := one_parts (Γ := Γ) (x*y)
  refine .andI ?_ ?_
  · dsimp only [posProduct]
    ipra_rw! [a.andE₁, a.andE₂, b.andE₁, b.andE₂, c.andE₁]
  · dsimp only [negProduct]
    ipra_rw! [a.andE₁, a.andE₂, b.andE₁, b.andE₂, c.andE₂]

private theorem law_at_product (p q x y : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (left : Γ ⊢[PRAAx] productLaw p x y)
    (right : Γ ⊢[PRAAx] productLaw q x y) : Γ ⊢[PRAAx] productLaw (p*q) x y := by
  have atXY := denominator_product p q (x*y) hp hq
  have atX := denominator_product p q x hp hq
  have atY := denominator_product p q y hp hq
  refine .andI ?_ ?_
  · dsimp only [posProduct]
    ipra_rw [atXY.andE₁, atX.andE₁, atX.andE₂, atY.andE₁, atY.andE₂, left.andE₁, left.andE₂,
      right.andE₁, right.andE₂]
    ipra_ring
  · dsimp only [negProduct]
    ipra_rw [atXY.andE₂, atX.andE₁, atX.andE₂, atY.andE₁, atY.andE₂, left.andE₁, left.andE₂,
      right.andE₁, right.andE₂]
    ipra_ring

private abbrev violations (m x y : PTm n) : PTm n :=
  (eqb (par m) one*eqb (Mobius.sq (succ m) m) zero)*
    (monus one (eqb (positive m (x*y)) (posProduct m x y)) +
     monus one (eqb (negative m (x*y)) (negProduct m x y)))

private abbrev checkBody : PTm 2 := violations (var 0) (fstT (var 1)) (sndT (var 1))

private theorem check_at (m w : PTm n) : inst2 checkBody m w = violations m (fstT w) (sndT w) := by
  simp only [checkBody, violations, posProduct, negProduct, inst2, subst_fstT, subst_sndT,
    subst_eqb, subst_ap2, subst_ap1, PTm.subst_monus, PTm.subst_add, PTm.subst_mul,
    JacobiCharacter.subst_positive, JacobiCharacter.subst_negative, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, one]

private theorem zero_of_law (m x y : PTm n) (law : Γ ⊢[PRAAx] productLaw m x y) :
    Γ ⊢[PRAAx] violations m x y ≐ zero := by
  have p := (congrMonus (.eqRefl one) (eqb_of_eq law.andE₁)).eqTrans (monus_self one)
  have q := (congrMonus (.eqRefl one) (eqb_of_eq law.andE₂)).eqTrans (monus_self one)
  exact mul_eq_zero_of_right ((congrAdd p q).eqTrans (add_zero zero))

private theorem law_of_zero (m x y : PTm n) (odd : Γ ⊢[PRAAx] par m ≐ one)
    (free : Γ ⊢[PRAAx] squarefree m) (h : Γ ⊢[PRAAx] violations m x y ≐ zero) :
    Γ ⊢[PRAAx] productLaw m x y := by
  have guard := (congrMul (eqb_of_eq odd) (eqb_of_eq free)).eqTrans (one_mul one)
  have z := ((congrMul guard (.eqRefl _)).eqTrans (one_mul _)).eqSymm.eqTrans h
  exact .andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left z))
    (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_right z))

private theorem positive_of_odd (m : PTm n) (odd : Γ ⊢[PRAAx] par m ≐ one) :
    Γ ⊢[PRAAx] le one m := by
  refine .orE (zero_or_succ m) ?_ ?_
  · ipra_branch h with [odd]
    have bad := odd.eqSymm.eqTrans ((congrAp1 parF h).eqTrans par_zero)
    exact .botE _ (Mobius.one_ne_zero'.impE bad)
  · ipra_branch h
    exact Common.one_le_of_pos h
private theorem induction_step (m w : PTm n) (prior : Γ ⊢[PRAAx] ap2 (sumF checkBody) m w ≐ zero) :
    Γ ⊢[PRAAx] inst2 checkBody m w ≐ zero := by
  rw [check_at]
  refine .orE (eq_or_ne (par m) one) ?_ ?_
  · ipra_branch odd with [prior]
    refine .orE (eq_or_ne (Mobius.sq (succ m) m) zero) ?_ ?_
    · ipra_branch free with [prior, odd]
      refine .orE (lt_or_eq_of_le (positive_of_odd m odd)) ?_ ?_
      · ipra_branch h with [prior, odd, free]
        let x := fstT w
        let y := sndT w
        have cut := peel m h odd free
        have atR := sum_zero_elim checkBody prior cut.cofactorLower
        rw [check_at] at atR
        have right := law_of_zero (cofactor m) x y cut.cofactorOdd cut.cofactorSquarefree atR
        have left := law_at_prime (lpf m) x y cut.prime cut.primeOdd
        have law := law_at_product (lpf m) (cofactor m) x y (Common.pos_of_two_le cut.prime.andE₁)
          cut.cofactorPositive left right
        unfold productLaw posProduct negProduct at law
        ipra_rw [← cut.factor] at law
        exact zero_of_law m x y law
      · ipra_branch h
        have law := law_at_one (Γ := (one ≐ m) :: squarefree m :: (par m ≐ one) :: Γ) (fstT w) (sndT w)
        unfold productLaw posProduct negProduct at law
        ipra_rw [h] at law
        exact zero_of_law m _ _ law
    · ipra_branch repeated
      exact mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne repeated))
  · ipra_branch even
    exact mul_eq_zero_of_left (mul_eq_zero_of_left (eqb_of_ne even))

/-- Both sign parts are multiplicative in the numerator of an odd squarefree modulus. -/
theorem squarefree_product (m x y : PTm n) (odd : Γ ⊢[PRAAx] par m ≐ one)
    (free : Γ ⊢[PRAAx] squarefree m) : Γ ⊢[PRAAx] productLaw m x y := by
  have h := strong_ind (Γ := Γ) checkBody induction_step m (pairT x y)
  rw [check_at] at h
  have value : Γ ⊢[PRAAx] violations m (fstT (pairT x y)) (sndT (pairT x y)) ≐ violations m x y := by
    ipra_congr (violations (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl m, fst_pair x y, snd_pair x y]
      using [violations, posProduct, negProduct]
  exact law_of_zero m x y odd free (value.eqSymm.eqTrans h)

#print axioms law_at_prime
#print axioms squarefree_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiNumeratorProduct
