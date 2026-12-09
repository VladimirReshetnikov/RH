import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusBounds
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.DivisorSums.DivisorCases
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! The finite Dirichlet inverse of the principal character at modulus `q` is
the Möbius function multiplied by the very same coprimality bit. Both halves
of the signed coefficient are actual divisor sums, with freely chosen prime
and summation cutoffs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMobiusReciprocal

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (GP GN G_at cancel_gen shift_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Probability.Independence (sum_scale)
open LeanProofs.IPRA.Signum (sg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitBit (q m : PTm n) : PTm n := eqb (gcd m q) one

@[simp] theorem subst_unitBit {k : ℕ} (σ : Fin n → PTm k) (q m : PTm n) :
    Syn.subst σ (unitBit q m) = unitBit (Syn.subst σ q) (Syn.subst σ m) := by
  simp only [unitBit,subst_eqb,gcd,subst_ex2,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem bit_congr (q : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] unitBit q a ≐ unitBit q b :=
  Common.congrEqb (congrGcd h (.eqRefl _)) (.eqRefl _)

/-- Multiply the ordinary signed divisor row by the principal character at
the divisor and at its complementary divisor. The packed parameter is
`⟨q,⟨B,m⟩⟩` with arithmetic index `m` and prime cutoff `B`. -/
def twist (g : PTm 2) : PTm 2 :=
  let d : PTm 2 := var 0
  let x : PTm 2 := var 1
  inst2 g d (sndT x) * (unitBit (fstT x) d * unitBit (fstT x) (quo (sndT (sndT x)) d))

private theorem twist_at (g : PTm 2) (q B m d : PTm n) :
    Γ ⊢[PRAAx] inst2 (twist g) d (pairT q (pairT B m)) ≐
      inst2 g d (pairT B m) * (unitBit q d * unitBit q (quo m d)) := by
  let x := pairT q (pairT B m)
  change Γ ⊢[PRAAx] inst2 (twist g) d x ≐ _
  have qx : Γ ⊢[PRAAx] fstT x ≐ q := fst_pair _ _
  have yx : Γ ⊢[PRAAx] sndT x ≐ pairT B m := snd_pair _ _
  have mx : Γ ⊢[PRAAx] sndT (sndT x) ≐ m :=
    (congrSnd yx).eqTrans (snd_pair B m)
  have qa : Γ ⊢[PRAAx] unitBit (fstT x) d ≐ unitBit q d :=
    Common.congrEqb (congrGcd (.eqRefl _) qx) (.eqRefl _)
  have qb : Γ ⊢[PRAAx] unitBit (fstT x) (quo (sndT (sndT x)) d) ≐ unitBit q (quo m d) :=
    Common.congrEqb (congrGcd (congrAp2 quoF mx (.eqRefl _)) qx) (.eqRefl _)
  change Γ ⊢[PRAAx] Syn.subst ![d,x] (twist g) ≐ _
  simp only [twist,subst_inst2,PTm.subst_mul,subst_unitBit,subst_fstT,subst_sndT,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (congrInst2 g (.eqRefl d) yx) (congrMul qa qb)

/-- At a positive divisor, the raw unit bits multiply to the bit of the
original index. The divisor indicator kills every other index. -/
private theorem twist_row (g : PTm 2) (q B m d μ : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hg : Γ ⊢[PRAAx] inst2 g d (pairT B m) ≐ (sg d * eqb (rem m d) zero) * μ) :
    Γ ⊢[PRAAx] inst2 (twist g) d (pairT q (pairT B m)) ≐ unitBit q m * inst2 g d (pairT B m) := by
  let Δ := (rem m d ≐ zero) :: (d ≐ succ (pred d)) :: Γ
  have fact : Δ ⊢[PRAAx] m ≐ d * quo m d := eq_of_dvd' Prf.hyp1 Prf.hyp0
  have mul : Δ ⊢[PRAAx] unitBit q d * unitBit q (quo m d) ≐ unitBit q m :=
    (CoprimeModulus.cop_mul_bit hq.wk.wk).eqSymm.eqTrans (bit_congr q fact.eqSymm)
  exact (twist_at g q B m d).eqTrans ((congrMul hg (.eqRefl _)).eqTrans
    ((DivisorCases.divisor_congr μ mul).eqTrans
      ((congrMul hg.eqSymm (.eqRefl _)).eqTrans (mul_comm _ _))))

def coefficient (g : PTm 2) (q B m K : PTm n) : PTm n :=
  ap2 (sumF (twist g)) K (pairT q (pairT B m))

private theorem scale (g : PTm 2) (q B m K : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hg : ∀ {k : ℕ} {Δ : List (Fm PTm k)} (d B' m' : PTm k), ∃ μ : PTm k,
      Δ ⊢[PRAAx] inst2 g d (pairT B' m') ≐ (sg d * eqb (rem m' d) zero) * μ) :
    Γ ⊢[PRAAx] coefficient g q B m K ≐ unitBit q m * ap2 (sumF g) K (pairT B m) := by
  refine sum_scale _ _ _ _ _ _ (.allI (.impI ?_))
  let d : PTm (n+1) := var 0
  let Δ := lt d (Syn.shift K) :: Γ.map Fm.shift
  obtain ⟨μ,e⟩ := hg (Δ := Δ) d (Syn.shift B) (Syn.shift m)
  simpa only [Syn.shift,subst_unitBit,subst_pairT] using
    twist_row g (Syn.shift q) (Syn.shift B) (Syn.shift m) d μ (shift_pos hq).wk e

private theorem bit_delta (q m : PTm n) :
    Γ ⊢[PRAAx] unitBit q m * eqb m one ≐ eqb m one := by
  refine .orE (eq_or_ne m one) ?_ ?_
  · have e : (m ≐ one) :: Γ ⊢[PRAAx] unitBit q m ≐ one :=
      (bit_congr q Prf.hyp0).eqTrans (eqb_of_eq (PowerResidue.gcd_one_left q))
    exact (congrMul e (.eqRefl _)).eqTrans (one_mul _)
  · have e := eqb_of_ne (Prf.hyp0 : neg (m ≐ one) :: Γ ⊢[PRAAx] _)
    exact (mul_eq_zero_of_right e).eqTrans e.eqSymm

/-- The coefficient of `χ_q * (μ χ_q)` is the Dirichlet unit. The equality
uses natural positive and negative parts and includes the index one. -/
theorem coefficient_identity (q B m K : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le (succ m) B)
    (hK : Γ ⊢[PRAAx] le (succ m) K) :
    Γ ⊢[PRAAx] coefficient GP q B m K ≐ coefficient GN q B m K + eqb m one := by
  have pos := scale GP q B m K (Common.pos_of_one_le hq)
    (fun d B' m' => ⟨muP B' d,(G_at d B' m').andE₁⟩)
  have negPart := scale GN q B m K (Common.pos_of_one_le hq)
    (fun d B' m' => ⟨muN B' d,(G_at d B' m').andE₂⟩)
  exact pos.eqTrans ((congrMul (.eqRefl _) (cancel_gen (Common.pos_of_one_le hm) hB hK)).eqTrans
    ((mul_add _ _ _).eqTrans (congrAdd negPart.eqSymm (bit_delta q m))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMobiusReciprocal
