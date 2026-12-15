import IPRADerivations.AnalyticNumberTheory.Riemann.DivisionReading
import IPRADerivations.AnalyticNumberTheory.Riemann.ProductBounds

/-! Read the degree branches and the coefficient word of `X^m − 1` in the packet language. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Reading `rootDegree` -/

/-- `residueWord(m, 0, 0, 1, p)`: the base-`p` word of the lower coefficients of `X^m − 1`. -/
abbrev residueTm (m p : PTm k) : PTm k :=
  app PacketPolynomial.residueWord (five m zero zero (succ zero) p)

/-- `factorSum(p, j, m, residueWord(m, 0, 0, 1, p))`. -/
abbrev factorTm (m p j : PTm k) : PTm k :=
  app PacketPolynomial.factorSum (four p j m (residueTm m p))

/-- The test bit `[j = 0]` as the packet computes it. -/
abbrev zeroBit (j : PTm k) : PTm k := leBit j (num 0) * leBit (num 0) j

theorem readRootDegree (m p j : PTm k) :
    Γ ⊢[PRAAx] app PacketPolynomial.rootDegree (six m zero zero (succ zero) p j) ≐
      sg (leBit (num 2) p) *
          (sg (zeroBit j) * m + monus (succ zero) (zeroBit j) * factorTm m p j) +
        monus (succ zero) (leBit (num 2) p) * num 0 :=
  readIte (readLeB (readNum 2 _) (readVar _ _))
    (readIte (readEqB (readVar _ _) (readNum 0 _)) (readVar _ _)
      (readCall4 _ (readVar _ _) (readVar _ _) (readVar _ _)
        (readCall5 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _))))
    (readNum 0 _)

/-! ## The remaining finite-field statement -/

/-- The prime test at `p = var 1`. -/
abbrev primeTest : Fm PTm 3 := le (succ zero) (ap1 primeCode (var 1))

/-- For prime `p` (the packet's test) with `p ≥ 2` and `j ≥ 1`:
`factorSum(p, j, m, residueWord(m, 0, 0, 1, p)) ≤ m`. Variables: `2 = m`, `1 = p`, `0 = j`. -/
abbrev factorBound : Fm PTm 3 :=
  primeTest ⟶ (le (num 2) (var 1) ⟶ (le (succ zero) (var 0) ⟶
    le (factorTm (var 2) (var 1) (var 0)) (var 2)))

/-- The three branches of `rootDegree`, in any context that has the factor count and the test. -/
theorem degree_core {Δ : List (Fm PTm 3)} (hf : Δ ⊢[PRAAx] factorBound) (hpc : Δ ⊢[PRAAx] primeTest) :
    Δ ⊢[PRAAx]
      le (app PacketPolynomial.rootDegree (six (var 2) zero zero (succ zero) (var 1) (var 0))) (var 2) := by
  refine le_congr (readRootDegree (var 2) (var 1) (var 0)).eqSymm (.eqRefl _) ?_
  refine .orE (lt_or_le (var 1) (num 2)) ?_ ?_
  · -- `p < 2`: the value is `0`.
    have hp : (lt (var 1) (num 2 : PTm 3) :: Δ) ⊢[PRAAx] lt (var 1) (num 2) := Prf.hyp0
    exact le_congr (ite_of_zero (leBit_of_lt hp)).eqSymm (.eqRefl _) (zero_le _)
  · have hp : (le (num 2 : PTm 3) (var 1) :: Δ) ⊢[PRAAx] le (num 2) (var 1) := Prf.hyp0
    refine le_congr (ite_of_succ (leBit_of_le hp)).eqSymm (.eqRefl _) ?_
    refine .orE (zero_or_succ (var 0)) ?_ ?_
    · -- `j = 0`: the value is `m`.
      have hj : ((var 0 ≐ zero : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx] var 0 ≐ zero :=
        Prf.hyp0
      have hb : ((var 0 ≐ zero : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx]
          zeroBit (var 0) ≐ succ zero :=
        (congrMul (leBit_of_le (le_congr hj.eqSymm (.eqRefl _) (le_refl _)))
          (leBit_of_le (zero_le _))).eqTrans (one_mul _)
      exact le_congr (ite_of_succ hb).eqSymm (.eqRefl _) (le_refl _)
    · -- `j ≥ 1`: the value is the factor count.
      have hj : ((var 0 ≐ succ (pred (var 0)) : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx]
          var 0 ≐ succ (pred (var 0)) := Prf.hyp0
      have hj1 : ((var 0 ≐ succ (pred (var 0)) : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx]
          le (succ zero) (var 0) :=
        le_congr (.eqRefl _) hj.eqSymm (Order.succ_le_succ (zero_le _))
      have hb : ((var 0 ≐ succ (pred (var 0)) : Fm PTm 3) :: le (num 2) (var 1) :: Δ) ⊢[PRAAx]
          zeroBit (var 0) ≐ zero :=
        (congrMul (leBit_of_lt hj1) (.eqRefl _)).eqTrans (zero_mul _)
      exact le_congr (ite_of_zero hb).eqSymm (.eqRefl _)
        (.impE (.impE (.impE hf.wk.wk hpc.wk.wk) hp.wk) hj1)

/-! ## The coefficients -/

/-- The body of `residueWord`: coefficient `i` times `p^i`. -/
abbrev resBody : E ["i", "d", "H", "u", "v", "p"] :=
  (modE (digitE (v "u") (v "H" + 2) (v "i") + v "p" - modE (digitE (v "v") (v "H" + 2) (v "i")) (v "p"))
    (v "p")) * powE (v "p") (v "i")

/-- The value of the body at index `i` and environment `e = (d, H, u, v, p)`. -/
abbrev resVal (e : Fin 5 → PTm k) (i : PTm k) : PTm k :=
  pmod (monus (pmod (ap2 quotientR (e 2) (pw (e 1 + num 2) i)) (e 1 + num 2) + e 4)
      (pmod (pmod (ap2 quotientR (e 3) (pw (e 1 + num 2) i)) (e 1 + num 2)) (e 4))) (e 4) *
    pw (e 4) i

theorem readResBody (i : PTm k) (e : Fin 5 → PTm k) :
    Γ ⊢[PRAAx] bodyAt resBody i e ≐ resVal e i :=
  readMul
    (readModE
      (readSub (readAdd (readDigit (readVar _ _) (readAdd (readVar _ _) (readNum _ _)) (readVar _ _))
          (readVar _ _))
        (readModE (readDigit (readVar _ _) (readAdd (readVar _ _) (readNum _ _)) (readVar _ _))
          (readVar _ _)))
      (readVar _ _))
    (readPow (readVar _ _) (readVar _ _))

theorem two_base : Γ ⊢[PRAAx] (zero + num 2 : PTm k) ≐ num 2 := zero_add _

/-- The constant coefficient: `(0 + p − 1) mod p = p − 1`. -/
theorem res_term_zero (e : Fin 5 → PTm k) (h1 : e 1 = zero) (h2 : e 2 = zero)
    (h3 : e 3 = succ zero) (hp : Γ ⊢[PRAAx] le (num 2) (e 4)) :
    Γ ⊢[PRAAx] resVal e zero ≐ monus (e 4) (succ zero) := by
  simp only [resVal, h1, h2, h3]
  have hp1 : Γ ⊢[PRAAx] le (succ zero) (e 4) := le_trans le_one_two hp
  exact (congrMul ((pmod_congr (congrMonus ((congrAdd (pmod_of_zero (pquo_zero_left _)) (.eqRefl (e 4))).eqTrans (zero_add _))
        ((pmod_congr ((pmod_congr ((congrAp2 quotientR (.eqRefl _) (pw_zero _)).eqTrans pquo_one_one) (.eqRefl _)).eqTrans
          (pmod_of_lt (le_congr (.eqRefl _) two_base.eqSymm (Order.succ_le_succ (zero_le _)))
            (le_congr (.eqRefl _) two_base.eqSymm (le_refl _)))) (.eqRefl (e 4))).eqTrans (pmod_of_lt hp1 hp))) (.eqRefl (e 4))).eqTrans
      (pmod_of_lt hp1 (lt_congr ((monus_succ _ _).eqTrans (congrPred (monus_zero _))).eqSymm (.eqRefl _)
        (le_congr (.eqRefl _) (Common.pos_of_one_le hp1).eqSymm (le_refl _))))) (pw_zero _)).eqTrans
    ((mul_succ _ _).eqTrans ((congrAdd (mul_zero _) (.eqRefl _)).eqTrans (zero_add _)))

/-- The higher coefficients: `(0 + p − 0) mod p = 0`. -/
theorem res_term_succ (e : Fin 5 → PTm k) (i : PTm k) (h1 : e 1 = zero) (h2 : e 2 = zero)
    (h3 : e 3 = succ zero) (hp : Γ ⊢[PRAAx] le (num 2) (e 4)) :
    Γ ⊢[PRAAx] resVal e (succ i) ≐ zero := by
  simp only [resVal, h1, h2, h3]
  have hP2 : Γ ⊢[PRAAx] le (num 2) (pw (zero + num 2) (succ i)) :=
    le_congr ((one_mul _).eqTrans two_base) (pw_succ _ _).eqSymm
      (mul_le_mul_right (zero + num 2) (pw_one_le (le_congr (.eqRefl _) two_base.eqSymm (Order.succ_le_succ (zero_le _))) i))
  exact (congrMul ((pmod_congr ((congrMonus ((congrAdd (pmod_of_zero (pquo_zero_left _)) (.eqRefl (e 4))).eqTrans (zero_add _))
        (pmod_of_zero (pmod_of_zero (pquo_of_lt (le_trans le_one_two hP2) hP2)))).eqTrans (monus_zero _)) (.eqRefl (e 4))).eqTrans
      (pmod_self (le_trans le_one_two hp))) (.eqRefl _)).eqTrans (zero_mul _)

/-! ## The word of `X^m − 1` -/

/-- `residueWord(m, 0, 0, 1, p) = p ∸ 1` for `m ≥ 1` and `p ≥ 2`. -/
theorem residue_eq (m p : PTm k) (hm : Γ ⊢[PRAAx] le (succ zero) m) (hp : Γ ⊢[PRAAx] le (num 2) p) :
    Γ ⊢[PRAAx] residueTm m p ≐ monus p (succ zero) := by
  let e5 : Fin 5 → PTm k := five m zero zero (succ zero) p
  have hp' : (Γ.map Fm.shift) ⊢[PRAAx] le (num 2) (Syn.shift p) := by
    have h := Order.shift_le hp; rwa [show Syn.shift (num 2 : PTm k) = num 2 by simp [Syn.shift]] at h
  exact (readAgg .total "i" resBody (readVar _ _)).eqTrans
    ((agg_sum_first resBody e5 hm ((readResBody _ _).eqTrans (res_term_succ (fun i => Syn.shift (e5 i)) (var 0)
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (zero : PTm k) = zero; simp [Syn.shift])
      (by show Syn.shift (succ zero : PTm k) = succ zero; simp [Syn.shift]) hp'))).eqTrans
      ((readResBody zero e5).eqTrans (res_term_zero e5 rfl rfl rfl hp)))

/-! ## The exponent bound (part of F2) -/

/-- `primeCode(p) ≥ 1` gives `rootDegree(m, 0, 0, 1, p, j) ≤ m`; variables `2 = m`, `1 = p`,
`0 = j`. The prime test is needed: over `Z/8` the four divisors `X − 1, X − 3, X − 5, X − 7` of
`X² − 1` are monic, of degree one and pairwise distinct, so the count would exceed `m = 2`. The
compiled product reads the exponent only at primes, so the restriction costs nothing. -/
abbrev degreeBound : Fm PTm 3 :=
  le (succ zero) (ap1 primeCode (var 1)) ⟶
    le (app PacketPolynomial.rootDegree (six (var 2) zero zero (succ zero) (var 1) (var 0))) (var 2)

theorem degree_inst (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound) (m p j : PTm k)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ ⊢[PRAAx] le (app PacketPolynomial.rootDegree (six m zero zero (succ zero) p j)) m := by
  have h := inst (Γ := Γ) hdeg ![j, p, m]
  simp only [degreeBound, Fm.subst_imp, subst_le, subst_ap1, subst_six, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  exact .impE h hpc

/-- The exponent bound from the factor count. -/
theorem degree_of_factor (hf : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorBound) :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound :=
  .impI (degree_core hf.wk Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
