import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWords
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWidenedBox

/-! # Transport of accepted words across a change of radix

Copying the digits always preserves acceptance. Conversely when the
centered box contains the cutoff, every accepted word in the wider
grid can be read back in the old base, with no extra multiplicity. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnSearch (read read_integer count centerColumn gridPoint gridPoint_integer
  radix widen narrow widen_lt widen_value)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C t H A Z R k j : PTm n}

theorem widen_accepted (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (ba : Γ ⊢[PRAAx] le (radix H) A)
    (ez : Γ ⊢[PRAAx] matEq Z (centerColumn d H) d one)
    (hk : Γ ⊢[PRAAx] lt k (count d H))
    (h : Γ ⊢[PRAAx] orbitWord E e d D C t H k ≐ one) :
    let j := widen d H A k
    Γ ⊢[PRAAx] lt j (pw A d) ⋏ (orbitBit E e d D C t (gridPoint Z d A j) ≐ one) ⋏
      (narrow Z d H A j ≐ k) := by
  have ix := gridPoint_integer A (widen d H A k) iz
  have eq := widen_value k ba ez
  have ok := orbitBit_congr D C t alg base ie ix (read_integer d H k) eq
  exact .andI (widen_lt d k ba) (.andI (ok.eqTrans h) (unique_index ix hk eq))

theorem narrow_accepted (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (ba : Γ ⊢[PRAAx] le (radix H) A)
    (ez : Γ ⊢[PRAAx] matEq Z (centerColumn d H) d one)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] lt j (pw A d))
    (h : Γ ⊢[PRAAx] orbitBit E e d D C t (gridPoint Z d A j) ≐ one)
    (ht : Γ ⊢[PRAAx] le t (pw R d)) (wide : Γ ⊢[PRAAx] le (C * R) H) :
    let k := narrow Z d H A j
    Γ ⊢[PRAAx] lt k (count d H) ⋏ (orbitWord E e d D C t H k ≐ one) ⋏
      (widen d H A k ≐ j) := by
  let k := narrow Z d H A j
  ipra_rcases accepted_index alg base ie (gridPoint_integer A j iz) hd h ht wide as ⟨hk,on,eq⟩
  have ha := le_trans (Common.one_le_succ (two*H)) ba
  exact .andI hk (.andI on (RationalDigitColumns.translate_injective Z ha (widen_lt d k ba) hj
    (matEq_trans (widen_value k ba ez) eq)))

#print axioms widen_accepted
#print axioms narrow_accepted

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
