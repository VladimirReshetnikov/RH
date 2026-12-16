import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm

/-! # Restricting a lattice congruence

In local row coordinates, a congruence asks that the product with Z
be integral. The index exponent after restriction by an integral map W
is at most the determinant valuation of any full-rank integral matrix U
whose rows satisfy the original congruence. The matrices may vary with
the prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (dvd_of_val_le)
open RationalMatrixAlgebra (integralRect matMul subst_integralRect subst_matMul)
open RationalPrimeValuation (value nonzero subst_value subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open PolynomialBisection (zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restriction_bound (p W Z U r s c t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hW : Γ ⊢[PRAAx] integralRect p W r s) (hU : Γ ⊢[PRAAx] integralRect p U s s)
    (hn : Γ ⊢[PRAAx] nonzero (determinant U s))
    (hUZ : Γ ⊢[PRAAx] integralRect p (matMul U Z s s c) s c)
    (hval : Γ ⊢[PRAAx] ZT.eq (value p (determinant U s)) (ZT.ofNat t)) :
    Γ ⊢[PRAAx] le (clearCost p (matMul W Z r s c) r c) t := by
  have cost := clearCost_le_det_val_of_left_integral p Z U s c hp hU hn hUZ
  exact le_trans (cost_integral_left p W Z r s c hp hW)
    (le_congr (add_zero _) (add_zero _) (zle_congr rfl (ZT.toZ_eq hval) cost))

def restrictionAt (p W Z U r s c I τ : PTm n) :=
  integralRect p W r s ⋏ integralRect p U s s ⋏ nonzero (determinant U s) ⋏
  integralRect p (matMul U Z s s c) s c ⋏
  ZT.eq (value p (determinant U s)) (ZT.ofNat (val p τ)) ⋏
  val p I ≐ clearCost p (matMul W Z r s c) r c

ipra_subst restrictionAt [subst_integralRect, subst_matMul, subst_nonzero, subst_determinant,
  ZT.subst_eq, subst_value, ZT.subst_ofNat, subst_val, subst_clearCost]

def restriction (p r s c I τ : PTm n) :=
  Fm.ex (restrictionAt (Syn.shift p) (fstT (var 0)) (fstT (sndT (var 0))) (sndT (sndT (var 0)))
    (Syn.shift r) (Syn.shift s) (Syn.shift c) (Syn.shift I) (Syn.shift τ))

def restrictions (r s c I τ : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift I+Syn.shift τ)) ⟶ prime (var 0) ⟶
    restriction (var 0) (Syn.shift r) (Syn.shift s) (Syn.shift c) (Syn.shift I) (Syn.shift τ))

ipra_subst restriction [Syn.shift_subst, Syn.subst_shift, subst_restrictionAt]
ipra_subst restrictions [Syn.shift_subst, Syn.subst_shift, subst_prime, subst_restriction]

variable {p W Z U r s c I τ : PTm n}

theorem restriction_of_matrices (h : Γ ⊢[PRAAx] restrictionAt p W Z U r s c I τ) :
    Γ ⊢[PRAAx] restriction p r s c I τ := by
  refine .exI (pairT W (pairT Z U)) ?_
  simp only [subst_restrictionAt, subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  ipra_rw [fst_pair W _,snd_pair W _,fst_pair Z U,snd_pair Z U] using [subst_restrictionAt]
  exact h

theorem restriction_val (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] restriction p r s c I τ) :
    Γ ⊢[PRAAx] le (val p I) (val p τ) := by
  unfold restriction at h
  ipra_obtain e := h with [hp] using [subst_prime,subst_val,subst_restrictionAt]
  unfold restrictionAt at e
  ipra_obtain ⟨hW,hU,hn,hUZ,hval,idx⟩ := e
  exact le_congr idx.eqSymm (.eqRefl _) (restriction_bound _ _ _ _ _ _ _ _ hp hW hU hn hUZ hval)

theorem restriction_dvd (hI : Γ ⊢[PRAAx] le one I) (hτ : Γ ⊢[PRAAx] le one τ)
    (h : Γ ⊢[PRAAx] restrictions r s c I τ) : Γ ⊢[PRAAx] dvd I τ := by
  refine dvd_of_val_le (Common.pos_of_one_le hI) (Common.pos_of_one_le hτ)
    (Order.lt_succ_of_le (le_add_right I τ)) (Order.lt_succ_of_le (le_add_left τ I)) ?_
  ipra_enter [hi,hp]
  have primeAt := prime_of_isP hp
  exact restriction_val primeAt ((h.allOpen.wk.wk.impE hi).impE primeAt)

#print axioms restriction_bound
#print axioms restriction_of_matrices
#print axioms restriction_val
#print axioms restriction_dvd

end LeanProofs.IPRA.Analysis.RationalLocalClearing
