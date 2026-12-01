import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.RingTheory.NonUnitalSubring.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Hungerford 제3장: 환

참고: `references/Hungerford/03 환.pdf`, `references/Hungerford/03 환.md`.
요청한 정의, 정리와 예제를 이 파일에 정리한다.
-/

namespace CKKSLean4.Hungerford.Chapter03

/-!
## 3.1 환의 정의
Ring : Z와 Z_n이 갖는 최소한의 기본적 성질을 공유하는 체계

환(ring)은 덧셈과 곱셈이 정의된 체계로, 덧셈에 관해 가환군이다.
곱셈은 결합법칙을 만족하고, 덧셈에 대해 왼쪽과 오른쪽 분배법칙을 만족한다.
교재의 환은 곱셈의 교환법칙이나 곱셈 항등원을 요구하지 않는다.

mathlib에서는 이 구조를 `NonUnitalRing`으로 표현한다. 이름의 `NonUnital`은
항등원이 없다는 뜻이 아니라 항등원을 가정하지 않는다는 뜻이다.
Lean에서는 연산의 결과도 같은 타입 `R`에 속하므로 닫힘이 타입에 포함된다.
-/

section RingDefinition  -- section ~ end 까지 하나의 선언으로 봄

variable (R : Type*) [NonUnitalRing R] -- 변수 할당 혹은 가정, Let의 의미, R을 NonUnitalRing으로 정의

-- `[NonUnitalRing R]`은 R에 위 환 구조가 주어졌다는 가정이다.
-- #check (0 : R)  -- #check Lean4에게 다음 선언을 확인하라.
-- #check fun (a b : R) => a + b
-- #check fun (a b : R) => a * b

/-!
### 환의 여덟 공리

교재 3.1절의 순서를 따른다. `R`은 타입이고 `a b c : R`은 그 원소이다.
아래 예제는 공리를 새로 선언하는 것이 아니라 `[NonUnitalRing R]`에서
사용할 수 있는 성질을 확인한다. `0 : R`이 있으므로 `R`은 비어 있지 않다.
-/

-- 공리 1. 덧셈에 대한 닫힘: 두 원소의 합도 R의 원소이다.
example (a b : R) : R := a + b

-- 공리 2. 덧셈의 결합법칙.
example (a b c : R) : a + (b + c) = (a + b) + c := by
  exact (add_assoc a b c).symm

-- 공리 3. 덧셈의 교환법칙.
example (a b : R) : a + b = b + a := by
  exact add_comm a b

-- 공리 4. 덧셈 항등원: 모든 a에 대하여 a + 0 = a이고 0 + a = a이다.
example : ∃ z : R, ∀ a : R, a + z = a ∧ z + a = a := by
  exact ⟨0, fun a => ⟨add_zero a, zero_add a⟩⟩

-- 공리 5. 덧셈 역원: 각 a에 대하여 a + x = 0인 x가 존재한다.
example (a : R) : ∃ x : R, a + x = 0 := by
  exact ⟨-a, add_neg_cancel a⟩

-- 공리 6. 곱셈에 대한 닫힘: 두 원소의 곱도 R의 원소이다.
example (a b : R) : R := a * b

-- 공리 7. 곱셈의 결합법칙.
example (a b c : R) : a * (b * c) = (a * b) * c := by
  exact (mul_assoc a b c).symm

-- 공리 8. 왼쪽과 오른쪽 분배법칙.
example (a b c : R) : a * (b + c) = a * b + a * c ∧
    (a + b) * c = a * c + b * c := by
  exact ⟨mul_add a b c, add_mul a b c⟩

end RingDefinition

/-!
## 가환환의 정의

가환환(commutative ring)은 곱셈의 교환법칙을 만족하는 환이다.
교재에서는 여기에도 곱셈 항등원을 요구하지 않는다. mathlib의 대응 구조는
`NonUnitalCommRing`이다.
-/

section CommutativeRingDefinition

variable (R : Type*) [NonUnitalCommRing R]

-- 공리 9 가환환에서 곱셈의 교환법칙을 사용할 수 있다.
example (a b : R) : a * b = b * a := by
  exact mul_comm a b

end CommutativeRingDefinition

/-!
## 항등원을 갖는 환의 정의

항등원을 갖는 환(ring with identity)은 모든 원소 `a`에 대해
`1 * a = a`와 `a * 1 = a`를 만족하는 곱셈 항등원 `1`을 갖는 환이다.
mathlib의 `Ring`은 곱셈 항등원을 요구하며, 곱셈의 교환법칙은 요구하지 않는다.
-/

section RingWithIdentityDefinition

variable (R : Type*) [Ring R]

-- 공리 10 `Ring` 구조에서 곱셈 항등원과 그 성질을 사용할 수 있다.
example (a : R) : 1 * a = a ∧ a * 1 = a := by
  exact ⟨one_mul a, mul_one a⟩

end RingWithIdentityDefinition

/-!
## 3.1 예제 8: 실수에서 실수로 가는 함수의 환

`T`는 실수 전체에서 실수 전체로 가는 모든 함수의 타입이다.
함수의 합과 곱은 각 입력에서 함숫값을 더하고 곱하는 점별 연산이다.
이 예제에는 연속성이나 미분 가능성의 가정이 필요하지 않다.
-/

section RealFunctionRing

abbrev T := ℝ → ℝ

variable (f g : T) (x : ℝ)

-- 함수의 덧셈과 곱셈은 각 점에서 실수의 덧셈과 곱셈으로 계산한다.
example : (f + g) x = f x + g x := by
  rfl

example : (f * g) x = f x * g x := by
  rfl

-- mathlib의 함수에 대한 가환환 구조를 사용한다.
-- `CommRing`은 곱셈 항등원을 포함하는 가환환이다.
example : CommRing T := by
  infer_instance

-- 영원소는 모든 입력에서 0인 함수이다.
example : (0 : T) = fun _ => 0 := by
  rfl

-- 곱셈 항등원은 모든 입력에서 1인 함수이다.
example : (1 : T) = fun _ => 1 := by
  rfl

-- 함수의 1은 항등함수 x ↦ x가 아니라 상수 함수 x ↦ 1이다.
example : f * 1 = f ∧ 1 * f = f := by
  exact ⟨mul_one f, one_mul f⟩

end RealFunctionRing

/-!
## 3.1 정역의 정의

정역(integral domain)은 `1 ≠ 0`인 항등원을 갖는 가환환으로,
모든 원소 `a`, `b`에 대해 `a * b = 0`이면 `a = 0` 또는 `b = 0`이다.
동일한 조건을 대우로 표현하면 `a ≠ 0`이고 `b ≠ 0`이면 `a * b ≠ 0`이다.
`1 ≠ 0`은 원소가 하나뿐인 영 환을 제외한다.

mathlib에서는 교재의 정역을 `[CommRing R] [IsDomain R]`으로 표현한다.
`CommRing`은 항등원을 갖는 가환환 구조이며, `IsDomain`은 비자명성과
곱셈의 소거 성질을 제공한다. `IsDomain` 자체는 곱셈의 교환법칙을
요구하지 않으므로 교재의 정의에 맞추려면 `CommRing`도 필요하다.
-/

section IntegralDomainDefinition

variable (R : Type*) [CommRing R] [IsDomain R]

-- 정역에서는 곱셈 항등원과 덧셈 항등원이 다르다.
example : (1 : R) ≠ 0 := by
  exact one_ne_zero

-- 공리 11: 곱이 0이면 적어도 한 인수가 0이다.
example (a b : R) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  exact (mul_eq_zero.mp h)

-- 공리 11의 대우: 두 인수가 모두 0이 아니면 곱도 0이 아니다.
example (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  exact mul_ne_zero ha hb

end IntegralDomainDefinition

/-!
## 3.1 체의 정의와 공리 12

체(field)는 `1 ≠ 0`인 항등원을 갖는 가환환으로, 다음 공리 12를 만족한다.

12. 모든 `a ≠ 0`에 대해 `a * x = 1`을 만족하는 원소 `x`가 존재한다.

이 `x`를 `a`의 곱셈 역원(multiplicative inverse)이라 하며 `a⁻¹`로 쓴다.
mathlib에서는 `[Field F]`로 체 구조를 가정한다. 공리 12는 0이 아닌
원소에만 적용된다. Lean에서는 `0⁻¹`도 표현할 수 있지만 `0 * 0⁻¹ = 1`은
성립하지 않는다.

교재의 체 정의에는 공리 11이 명시되어 있지 않지만, 체에서는 공리 11도
성립하므로 모든 체는 정역이다. 이는 교재 정리 3.8에서 다룬다.
-/

section FieldDefinition

variable (F : Type*) [Field F]

-- 체에서는 1과 0이 다르다.
example : (1 : F) ≠ 0 := by
  exact one_ne_zero

-- 공리 12 a ≠ 0이면 x = a⁻¹이 방정식 a * x = 1의 해이다.
example (a : F) (ha : a ≠ 0) : ∃ x : F, a * x = 1 := by
  exact ⟨a⁻¹, mul_inv_cancel₀ ha⟩

-- mathlib은 체가 정역임을 이미 알고 있다.
example : IsDomain F := by
  infer_instance

end FieldDefinition

/-!
## 3.1 정리 3.1: 두 환의 곱집합(Cartesian product)

환 `R`, `S`의 곱집합(Cartesian product) `R × S`에서 덧셈과 곱셈을
각 좌표별로 정의하면 `R × S`도 환이다. 두 환이 모두 가환환이면
`R × S`도 가환환이다. 교재의 환에는 곱셈 항등원을 가정하지 않는다.

mathlib은 이 좌표별 연산과 환 구조를 이미 제공한다. 아래에서는 그 구조를
재사용하고, 곱셈의 교환법칙이 각 좌표에서 따라옴을 확인한다.
-/

section ProductRings

variable (R S : Type*) [NonUnitalRing R] [NonUnitalRing S]

-- 순서쌍의 덧셈과 곱셈은 각각 같은 위치의 성분끼리 계산한다.
example (r r' : R) (s s' : S) :
    (r, s) + (r', s') = (r + r', s + s') := by
  rfl

example (r r' : R) (s s' : S) :
    (r, s) * (r', s') = (r * r', s * s') := by
  rfl

-- mathlib의 곱 타입 환 구조를 사용한다: 각 환 공리가 좌표별로 성립한다.
-- `NonUnitalRing (R × S)`는 명제가 아닌 구조이므로 `abbrev`로 적는다.
abbrev productRing : NonUnitalRing (R × S) := by
  infer_instance

end ProductRings

section ProductCommutativeRings

variable (R S : Type*) [NonUnitalCommRing R] [NonUnitalCommRing S]

-- 두 가환환의 곱에도 mathlib의 가환환 구조가 주어진다.
abbrev productCommRing : NonUnitalCommRing (R × S) := by
  infer_instance

-- 각 좌표에서 곱셈이 가환이므로 순서쌍의 곱셈도 가환이다.
example (r r' : R) (s s' : S) : (r, s) * (r', s') = (r', s') * (r, s) := by
  exact Prod.ext (mul_comm r r') (mul_comm s s')

end ProductCommutativeRings

/-!
## 3.1 부분환의 정의

환 `R`의 부분집합 `S`가 `R`에서 사용하던 덧셈과 곱셈에 관해서
그 자체로 환이면 `S`를 `R`의 부분환(subring)이라 한다.

교재는 부분환에 `R`의 곱셈 항등원이 속할 것을 요구하지 않는다.
이에 대응하는 mathlib의 구조는 `NonUnitalSubring R`이다. 이 구조에는
부분집합과 그 집합이 0을 포함하고 덧셈, 곱셈, 덧셈 역원에 대해
닫혀 있다는 정보가 함께 들어 있다. 이 조건으로 환 구조를 얻는 것은
교재 정리 3.2와 연결된다.

mathlib의 `Subring R`은 이와 달리 `R`의 곱셈 항등원 `1`도 포함해야 한다.
-/

section SubringDefinition

variable (R : Type*) [NonUnitalRing R]
variable (S : NonUnitalSubring R)

-- S는 R의 부분환이고, `a ∈ S`는 R의 원소 a가 S에 속한다는 뜻이다.
example : (0 : R) ∈ S := by
  exact S.zero_mem

example (a b : R) (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S := by
  exact S.add_mem ha hb

example (a b : R) (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := by
  exact S.mul_mem ha hb

example (a : R) (ha : a ∈ S) : -a ∈ S := by
  exact S.neg_mem ha

-- S에 속하는 원소들의 타입은 R에서 물려받은 연산으로 환을 이룬다.
example : NonUnitalRing S := by
  infer_instance

end SubringDefinition

/-!
## 3.1 예제 17: 연속함수의 부분환

예제 8의 `T = ℝ → ℝ`에서, 연속함수 전체 `S`는 `T`의 부분환이다.
연속함수의 합과 곱은 연속이고, 영함수와 연속함수의 덧셈 역원도 연속이다.
함수의 연산은 예제 8에서처럼 각 점의 함숫값에 적용한다.
-/

section ContinuousFunctionSubring

-- `carrier`는 S에 속하는 원소들의 집합이다. `Continuous f`는 f가 연속이라는 뜻이다.
def continuousRealFunctions : NonUnitalSubring T where
  carrier := {f | Continuous f}
  -- 영함수는 상수함수이므로 연속이다.
  zero_mem' := continuous_const
  -- 연속함수의 합은 연속이다.
  add_mem' := by
    intro f g hf hg
    exact hf.add hg
  -- 연속함수의 곱은 연속이다.
  mul_mem' := by
    intro f g hf hg
    exact hf.mul hg
  -- 연속함수의 덧셈 역원도 연속이다.
  neg_mem' := by
    intro f hf
    exact hf.neg

-- 이 부분환에 속한다는 것과 연속이라는 것은 같은 조건이다.
example (f : T) : f ∈ continuousRealFunctions ↔ Continuous f := by
  rfl

end ContinuousFunctionSubring

/-!
## 3.1 정리 3.2: 부분환 판정법

환 `R`의 부분집합 `S`가 다음 네 조건을 만족하면 `S`는 `R`의 부분환이다.

1. `a, b ∈ S`이면 `a + b ∈ S`이다.
2. `a, b ∈ S`이면 `a * b ∈ S`이다.
3. `0 ∈ S`이다.
4. `a ∈ S`이면 `a + x = 0`을 만족하는 `x ∈ S`가 존재한다.

나머지 환의 법칙은 `R`에서 성립하므로 `S`의 원소에도 성립한다.
mathlib의 `NonUnitalSubring`을 만들 때 네 번째 조건은 `-a ∈ S`로
표현한다. 아래 증명에서는 교재의 해 `x`가 `-a`와 같음을 보인다.
-/

section SubringCriterion

variable (R : Type*) [NonUnitalRing R] (S : Set R)

theorem subring_of_four_conditions
    (hadd : ∀ a b : R, a ∈ S → b ∈ S → a + b ∈ S)
    (hmul : ∀ a b : R, a ∈ S → b ∈ S → a * b ∈ S)
    (hzero : (0 : R) ∈ S)
    (hinv : ∀ a : R, a ∈ S → ∃ x : R, x ∈ S ∧ a + x = 0) :
    ∃ U : NonUnitalSubring R, (U : Set R) = S := by
  refine ⟨{ carrier := S
            zero_mem' := hzero
            add_mem' := ?_
            mul_mem' := ?_
            neg_mem' := ?_ }, rfl⟩
  · intro a b ha hb
    exact hadd a b ha hb
  · intro a b ha hb
    exact hmul a b ha hb
  · intro a ha
    obtain ⟨x, hx, hax⟩ := hinv a ha
    -- a + x = 0인 해 x는 R에서 a의 덧셈 역원 -a와 같다.
    have hx_eq : x = -a := by
      calc
        x = 0 + x := (zero_add x).symm
        _ = (-a + a) + x := by rw [neg_add_cancel]
        _ = -a + (a + x) := add_assoc (-a) a x
        _ = -a := by rw [hax, add_zero]
    rw [hx_eq] at hx
    exact hx

end SubringCriterion

/-!
## 3.2 환의 기본성질: 정리 3.3

환 `R`의 임의의 원소 `a`에 대해 방정식 `a + x = 0`은 유일한 해를 갖는다.
그 해를 `a`의 덧셈 역원(additive inverse) `-a`로 쓴다.

증명의 핵심은 다음과 같다.
* 존재: 환의 덧셈 역원 성질에 의해 `a + (-a) = 0`이다.
* 유일성: 다른 해 `x`에 대해 양변에 `-a`를 더하면 `x = -a`이다.
  또한, 덧셈에서 교환법칙이 적용하므로 -a는 환 R에서 a의 유일한 해가 된다.

즉, 해의 유일성을 통해 뺄셈 연산을 정의한다.

Lean의 `∃! x : R, ...`는 조건을 만족하는 `x`가 정확히 하나 존재한다는 뜻이다.
곱셈은 사용하지 않으며 곱셈 항등원이나 곱셈의 교환법칙도 필요하지 않다.
-/

section RingBasicProperties

variable (R : Type*) [NonUnitalRing R]

theorem exists_unique_add_eq_zero (a : R) : ∃! x : R, a + x = 0 := by
  -- 해로 -a를 제시하고, 해인지와 유일한지를 차례로 보인다.
  refine ⟨-a, add_neg_cancel a, ?_⟩
  intro x hx
  -- hx : a + x = 0. 등식의 왼쪽에 -a를 더해 x = -a를 얻는다.
  calc
    x = 0 + x := (zero_add x).symm
    _ = (-a + a) + x := by rw [neg_add_cancel]
    _ = -a + (a + x) := add_assoc (-a) a x
    _ = -a := by rw [hx, add_zero]

/-!
## 3.2 정리 3.4: 덧셈의 소거법칙

환 `R`의 원소 `a`, `b`, `c`에 대하여 `a + b = a + c`이면 `b = c`이다.
등식의 양변에 `-a`를 더한 뒤 결합법칙과 덧셈 역원 성질을 적용한다.
곱셈의 성질이나 곱셈 항등원은 필요하지 않다.
-/

theorem add_left_cancel_in_ring (a b c : R) (h : a + b = a + c) : b = c := by
  calc
    b = -a + (a + b) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -a + (a + c) := congrArg (fun x : R => -a + x) h
    _ = c := by rw [← add_assoc, neg_add_cancel, zero_add]

-- mathlib에 이미 있는 덧셈의 왼쪽 소거법칙으로도 같은 결론을 얻을 수 있다.
example (a b c : R) (h : a + b = a + c) : b = c := by
  exact add_left_cancel h

/-!
## 3.2 정리 3.5: 영과 덧셈 역원의 성질

임의의 환 `R`과 원소 `a`, `b`에 대해 다음 성질이 성립한다.
교재의 순서대로 mathlib의 정리를 사용하여 확인한다. 곱셈의 교환법칙은
필요하지 않으므로 곱의 순서에 주의한다.

환에서 곱셈의 거듭제곱 연산을 통해 "지수"를 도입한다.
또, 환에서 여러 번의 덧셈을 통해 서로 다른 원소 간 곱을 정의한다.
-/

-- (1) 영을 어느 쪽에 곱해도 영이다. 특히 0 * 0 = 0이다.
example (a : R) : a * 0 = 0 ∧ 0 * a = 0 ∧ (0 : R) * 0 = 0 := by
  exact ⟨mul_zero a, zero_mul a, zero_mul 0⟩

-- (2) 한 인수의 덧셈 역원을 곱하면 곱의 덧셈 역원이 된다.
example (a b : R) : a * (-b) = -(a * b) ∧ (-a) * b = -(a * b) := by
  exact ⟨mul_neg a b, neg_mul a b⟩

-- (3) 덧셈 역원을 두 번 취하면 원래 원소가 된다.
example (a : R) : -(-a) = a := by
  exact neg_neg a

-- (4) 합의 덧셈 역원은 각 덧셈 역원의 합이다.
example (a b : R) : -(a + b) = -a + (-b) := by
  exact neg_add a b

-- (5) 뺄셈을 덧셈 역원으로 바꾼 뒤 (3), (4)를 적용한다.
example (a b : R) : -(a - b) = -a + b := by
  rw [sub_eq_add_neg, neg_add, neg_neg]

-- (6) 두 인수 모두 덧셈 역원으로 바꾸면 곱은 변하지 않는다.
example (a b : R) : (-a) * (-b) = a * b := by
  exact neg_mul_neg a b

end RingBasicProperties

-- (7)은 곱셈 항등원 1이 존재하는 환에서만 서술한다.
section RingWithIdentityProperties

variable (R : Type*) [Ring R]

example (a : R) : (-1 : R) * a = -a := by
  exact neg_one_mul a

end RingWithIdentityProperties

/-!
## 3.2 정리 3.6: 뺄셈을 이용한 부분환 판정법

환 `R`의 공집합이 아닌 부분집합 `S`가 뺄셈과 곱셈에 대해 닫혀 있으면
`S`는 `R`의 부분환이다. 곱셈 항등원이 존재하거나 `S`에 속할 필요는 없다.

증명: `c ∈ S`를 택하면 `c - c = 0 ∈ S`이다. 이어서 `a ∈ S`에 대해
`0 - a = -a ∈ S`이고, `a, b ∈ S`이면 `a - (-b) = a + b ∈ S`이다.
이로써 정리 3.2의 네 조건을 모두 만족한다.

즉, 덧셈 연산에 대해 닫혀있고, 해를 가진다는 환의 기본적 성질에서 도출했다.
-/

section SubringSubtractionCriterion

variable (R : Type*) [NonUnitalRing R] (S : Set R)

theorem subring_of_sub_mul_closed
    (hne : S.Nonempty)
    (hsub : ∀ a b : R, a ∈ S → b ∈ S → a - b ∈ S)
    (hmul : ∀ a b : R, a ∈ S → b ∈ S → a * b ∈ S) :
    ∃ U : NonUnitalSubring R, (U : Set R) = S := by
  -- 공집합이 아니므로 c ∈ S가 존재하고, c - c = 0이다.
  obtain ⟨c, hc⟩ := hne
  have hzero : (0 : R) ∈ S := by
    simpa only [sub_self] using hsub c c hc hc
  -- 0 - a = -a이므로 덧셈 역원에 대해서도 닫혀 있다.
  have hneg : ∀ a : R, a ∈ S → -a ∈ S := by
    intro a ha
    simpa only [zero_sub] using hsub 0 a hzero ha
  -- a - (-b) = a + b이므로 덧셈에 대해서도 닫혀 있다.
  have hadd : ∀ a b : R, a ∈ S → b ∈ S → a + b ∈ S := by
    intro a b ha hb
    simpa only [sub_neg_eq_add] using hsub a (-b) ha (hneg b hb)
  -- 네 조건을 갖추었으므로 앞에서 증명한 정리 3.2를 적용한다.
  apply subring_of_four_conditions R S hadd hmul hzero
  intro a ha
  exact ⟨-a, hneg a ha, add_neg_cancel a⟩

end SubringSubtractionCriterion

/-!
## 3.2 가역원과 역원의 정의

항등원을 갖는 환 `R`의 원소 `a`에 대해, 어떤 `u : R`이
`a * u = 1`과 `u * a = 1`을 모두 만족하면 `a`를 가역원(unit)이라 한다.
이때 `u`는 `a`의 곱셈 역원(multiplicative inverse)이고 교재에서는
`a⁻¹`로 표기한다. 곱셈이 가환이라는 가정이 없으므로 양쪽 조건을 적는다.

mathlib에서 `IsUnit a`는 `a`가 가역원이라는 명제이다. `Rˣ`는 가역원과
그 역원 등 관련 정보가 함께 들어 있는 타입이다. 임의의 환 `R`에는 모든
원소에 대한 `a⁻¹` 연산이 주어지는 것은 아니므로, 아래에서는 역원을
`u : R`로 나타낸다.

가역원과 역원은 서로 한 세트이다. 다만, 서로 다를 필요는 없다.
Ex. Z에서 -1은 자기 자신이 가역원이자 역원이다. 1도 마찬가지이다.
-/

section UnitsDefinition

variable (R : Type*) [Ring R]

-- 교재의 정의와 mathlib의 IsUnit 표현은 동치이다.
example (a : R) : IsUnit a ↔ ∃ u : R, a * u = 1 ∧ u * a = 1 := by
  exact isUnit_iff_exists

-- a가 가역원이면 양쪽에서 곱해 1이 되는 역원 u를 얻을 수 있다.
example (a : R) (ha : IsUnit a) : ∃ u : R, a * u = 1 ∧ u * a = 1 := by
  exact isUnit_iff_exists.mp ha

-- 반대로 그런 u가 존재하면 a는 가역원이다.
example (a u : R) (hau : a * u = 1) (hua : u * a = 1) : IsUnit a := by
  exact isUnit_iff_exists.mpr ⟨u, hau, hua⟩

end UnitsDefinition

/-!
## 3.2 예제 6: 체의 영이 아닌 원소는 가역원

실수체 `ℝ`에서 `a ≠ 0`이면 `a`의 곱셈 역원 `a⁻¹ = 1 / a`가 존재한다.
이는 실수뿐 아니라 임의의 체 `F`에서도 성립한다. 공리 12로부터
`a * a⁻¹ = 1`이고, 곱셈의 교환법칙에 의해 `a⁻¹ * a = 1`이다.
따라서 앞에서 살펴본 가역원의 정의를 만족한다.
-/

section FieldUnitExample

variable (F : Type*) [Field F]

-- a⁻¹을 역원으로 제시하여 양쪽 곱이 1임을 확인한다.
example (a : F) (ha : a ≠ 0) : IsUnit a := by
  apply isUnit_iff_exists.mpr
  refine ⟨a⁻¹, mul_inv_cancel₀ ha, ?_⟩
  -- 체에서는 곱셈이 가환이므로 곱의 순서를 바꿀 수 있다.
  rw [mul_comm]
  exact mul_inv_cancel₀ ha

-- 위 사실을 실수체에 적용한 경우이다.
example (a : ℝ) (ha : a ≠ 0) : IsUnit a := by
  apply isUnit_iff_exists.mpr
  exact ⟨a⁻¹, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha⟩

end FieldUnitExample

/-!
## 3.2 예제 7: 2 × 2 실수 행렬의 가역원

실수 `a, b, c, d`에 대해 `A = !![a, b; c, d]`라 하자.
행렬식 `a * d - b * c`가 0이 아니면 `A`는 가역행렬(invertible matrix)이다.
교재에서 주어진 역행렬은 다음과 같다.

```
       [ d / (ad - bc)   -b / (ad - bc) ]
A⁻¹ =  [                                 ]
       [-c / (ad - bc)    a / (ad - bc) ]
```

아래에서 이 행렬을 직접 제시하고 양쪽에서 곱한 결과가 항등행렬임을 확인한다.
`Matrix (Fin 2) (Fin 2) ℝ`은 실수 성분의 2 × 2 행렬 타입이다.
-/

section InvertibleMatrixExample

example (a b c d : ℝ) (h : a * d - b * c ≠ 0) :
    IsUnit (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h1 : d * a - b * c ≠ 0 := by
    convert h using 1
    ring
  have h2 : -(c * b) + a * d ≠ 0 := by
    convert h using 1
    ring
  -- 교재의 역행렬을 제시하고 두 방향의 행렬곱을 확인한다.
  apply isUnit_iff_exists.mpr
  refine ⟨!![d / (a * d - b * c), -b / (a * d - b * c);
             -c / (a * d - b * c), a / (a * d - b * c)], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h, h1, h2] <;>
      ring_nf
    nlinarith [mul_inv_cancel₀ h2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h, h1, h2] <;>
      ring_nf
    nlinarith [mul_inv_cancel₀ h2]

/-!
### 구체적인 예: 교재의 행렬 A

`A = !![3, 2; 7, 5]`의 행렬식은 `3 * 5 - 2 * 7 = 1`이고,
교재의 공식에 따른 역행렬은 `B = !![5, -2; -7, 3]`이다.
행렬 환의 원소인 `A`는 가역원이고, 그 곱셈 역원이 행렬 `B`이다.
-/

def example7A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 2; 7, 5]

def example7AInverse : Matrix (Fin 2) (Fin 2) ℝ := !![5, -2; -7, 3]

-- B가 A의 역행렬임을 양쪽 행렬곱으로 확인한다.
theorem example7A_inverse :
    example7A * example7AInverse = 1 ∧ example7AInverse * example7A = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [example7A, example7AInverse, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [example7A, example7AInverse, Matrix.mul_apply, Fin.sum_univ_two]

-- 위 역행렬을 통해 A가 행렬 환의 가역원임을 확인한다.
example : IsUnit example7A := by
  exact isUnit_iff_exists.mpr ⟨example7AInverse, example7A_inverse.1, example7A_inverse.2⟩

end InvertibleMatrixExample

/-!
## 3.2 영인자의 정의

환 `R`의 원소 `a`가 0이 아니고, 어떤 0이 아닌 원소 `c`에 대하여
`a * c = 0` 또는 `c * a = 0`이면 `a`를 영인자(zero divisor)라 한다.
곱셈이 가환일 필요는 없으므로 두 순서를 모두 고려한다.

참고 자료의 전사본은 교재의 정의에 `c ≠ 0` 조건이 인쇄되지 않았다고
표시한다. 이 조건이 없으면 `c = 0`을 택할 수 있어 모든 0이 아닌 원소가
영인자가 된다. 여기서는 뒤따르는 예제 및 정역의 성질과 일치하도록
`c ≠ 0`을 포함한 통상적인 정의를 명시적으로 사용한다.
-/

section ZeroDivisorDefinition

variable (R : Type*) [NonUnitalRing R]

-- 곱셈 항등원이나 곱셈의 교환법칙은 가정하지 않는다.
def IsHungerfordZeroDivisor (a : R) : Prop :=
  a ≠ 0 ∧ ∃ c : R, c ≠ 0 ∧ (a * c = 0 ∨ c * a = 0)

-- 두 원소가 모두 0이 아니고 곱이 0이면 a는 영인자이다.
example (a c : R) (ha : a ≠ 0) (hc : c ≠ 0) (h : a * c = 0) :
    IsHungerfordZeroDivisor R a := by
  exact ⟨ha, c, hc, Or.inl h⟩

end ZeroDivisorDefinition

/-!
## 3.2 정리 3.7: 정역의 곱셈 소거법칙
정역이 영인자를 갖지 않는다는 성질 덕분에 소거법칙을 증명할 수 있고, 이어서 체가 정역임을 보일 수 있다.

정역 `R`에서 `a ≠ 0`이고 `a * b = a * c`이면 `b = c`이다.
두 곱의 차를 인수분해하면 `a * (b - c) = 0`이다. 정역에는 영인자가
없으므로 `a ≠ 0`에서 `b - c = 0`이고 따라서 `b = c`이다.
`a ≠ 0`이라는 가정은 필수적이다.
-/

section DomainCancellation

variable (R : Type*) [CommRing R] [IsDomain R]

theorem domain_mul_left_cancel (a b c : R) (ha : a ≠ 0)
    (h : a * b = a * c) : b = c := by
  have hprod : a * (b - c) = 0 := by
    rw [mul_sub, h, sub_self]
  have hdiff : b - c = 0 := (mul_eq_zero.mp hprod).resolve_left ha
  exact sub_eq_zero.mp hdiff

end DomainCancellation

/-!
## 3.2 정리 3.8: 모든 체는 정역이다

체 `F`는 `1 ≠ 0`인 항등원을 갖는 가환환이다. 따라서 정역임을 확인하려면
`a * b = 0`일 때 `a = 0` 또는 `b = 0`임을 보이면 된다.

`b = 0`이면 바로 성립한다. `b ≠ 0`이면 `b`의 역원 `b⁻¹`이 존재하므로
`a = (a * b) * b⁻¹ = 0`이다. 아래에서 이 공리 11을 교재의 방식으로
확인하고, mathlib의 `IsDomain` 구조도 확인한다.
-/

section FieldIsDomain

variable (F : Type*) [Field F]

theorem field_product_eq_zero (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases hb : b = 0
  · exact Or.inr hb
  · left
    calc
      a = a * 1 := (mul_one a).symm
      _ = a * (b * b⁻¹) := by rw [mul_inv_cancel₀ hb]
      _ = (a * b) * b⁻¹ := (mul_assoc a b b⁻¹).symm
      _ = 0 := by rw [h, zero_mul]

-- mathlib에서는 Field F가 IsDomain F 구조를 제공한다.
example : IsDomain F := by
  infer_instance

end FieldIsDomain

/-!
## 3.2 정리 3.9: 유한 정역은 체이다

원소의 개수가 유한한 정역 `R`은 체이다. `a ≠ 0`일 때 함수
`x ↦ a * x`를 생각하자. 정리 3.7의 소거법칙에 의해 이 함수는 단사이다.
유한한 집합에서 자기 자신으로 가는 단사 함수는 전사이므로, 어떤 `x`에
대해 `a * x = 1`이다. 따라서 0이 아닌 모든 원소가 곱셈 역원을 갖는다.

`[Finite R]`은 `R`의 원소가 유한하다는 가정이다. mathlib의 `IsField R`은
기존 환 연산이 체의 성질을 만족한다는 명제이며, `Field R`은 역원 연산도
포함하는 구조이다. 아래에서는 먼저 교재의 논법으로 `IsField R`을 증명한다.
-/

section FiniteDomainIsField

variable (R : Type*) [CommRing R] [IsDomain R] [Finite R]

theorem finite_domain_is_field : IsField R := by
  refine ⟨⟨1, 0, one_ne_zero⟩, mul_comm, ?_⟩
  intro a ha
  -- a를 곱하는 함수는 정리 3.7에 의해 단사이다.
  have hinjective : Function.Injective (fun x : R => a * x) := by
    intro b c hbc
    exact domain_mul_left_cancel R a b c ha hbc
  -- 유한 집합의 자기 자신으로 가는 단사 함수는 전사이다.
  have hsurjective : Function.Surjective (fun x : R => a * x) :=
    Finite.surjective_of_injective hinjective
  -- 전사이므로 1에 대응하는 원소 x가 있다.
  exact hsurjective 1

-- 증명한 성질로부터 기존 환 구조를 확장하는 Field 구조를 얻는다.
noncomputable abbrev finiteDomainField : Field R :=
  (finite_domain_is_field R).toField

end FiniteDomainIsField

/-!
## 3.3 환의 동형과 동형사상의 정의

환 `R`과 `S` 사이에 다음 세 조건을 만족하는 함수 `f : R → S`가 존재하면
두 환이 동형(isomorphic)이라고 하고, `f`를 동형사상(isomorphism)이라 한다.

1. 단사(injective): `f a = f b`이면 `a = b`이다.
2. 전사(surjective): 모든 `s : S`에 대해 `f a = s`인 `a : R`이 존재한다.
3. 덧셈과 곱셈 보존: `f (a + b) = f a + f b`, `f (a * b) = f a * f b`이다.

단사와 전사를 함께 전단사(bijective)라고 한다. 동형사상은 원소를 일대일로
대응시키면서 두 연산을 보존하므로, 원소의 이름은 달라도 환의 구조가 같다.
교재의 정의처럼 `R`과 `S`에 곱셈 항등원을 가정하지 않는다.

환의 동형 사상을 통해 환의 덧셈과 곱셈 연산이 보존된다.

mathlib에서 `R ≃+* S`는 동형사상과 역함수 및 연산 보존 성질을 함께 담은
`RingEquiv R S` 타입이다. 이 구조 자체는 곱셈 항등원을 요구하지 않는다.
두 환이 동형이라는 존재 명제는 `Nonempty (R ≃+* S)`로 나타낼 수 있다.
-/

section RingIsomorphismDefinition

variable (R S : Type*) [NonUnitalRing R] [NonUnitalRing S]
variable (f : R ≃+* S)

-- 동형사상은 단사이다: 서로 다른 원소가 같은 원소에 대응하지 않는다.
example (a b : R) (h : f a = f b) : a = b := by
  exact f.injective h

-- 동형사상은 전사이다: S의 모든 원소가 R의 어떤 원소에 대응한다.
example (s : S) : ∃ a : R, f a = s := by
  exact f.surjective s

-- 동형사상은 덧셈과 곱셈을 보존한다.
example (a b : R) : f (a + b) = f a + f b := by
  exact f.map_add a b

example (a b : R) : f (a * b) = f a * f b := by
  exact f.map_mul a b

-- f가 주어졌으므로 R과 S 사이에 동형사상이 존재한다.
example : Nonempty (R ≃+* S) := by
  exact ⟨f⟩

end RingIsomorphismDefinition

/-
직관적으로 동형 사상은 대칭적이나, 정의를 보면 동형 사상 f : R -> S은 환 R에서 S로 가는 사상이다.
따라서 정의 상 비대칭적이나, 미적분학의 역함수 정리에 의해 역함수 g : S -> R가 동형, 전단사 함수임을 보이면 대칭적으로 보일 수 있다.
-/

/-!
## 3.3 환 준동형사상의 정의

환 `R`, `S`에 대해 함수 `f : R → S`가 임의의 `a, b : R`에 대해
다음 두 조건을 만족하면 `f`를 환 준동형사상(ring homomorphism)이라 한다.

1. 덧셈 보존: `f (a + b) = f a + f b`.
2. 곱셈 보존: `f (a * b) = f a * f b`.

준동형사상에는 단사나 전사를 요구하지 않는다. 동형사상은 이 두 연산을
보존하고 전단사이므로 준동형사상이기도 하다. 교재의 정의는 곱셈 항등원의
존재나 보존을 요구하지 않는다. 예를 들어 교재의 영함수는 준동형사상이다.

mathlib에서는 교재의 정의에 `R →ₙ+* S` (`NonUnitalRingHom R S`)를 사용한다.
이 구조는 `f 0 = 0`도 포함하며, 환에서는 덧셈 보존으로부터 따라온다.
반면 `R →+* S` (`RingHom R S`)는 곱셈 항등원 `1`의 보존도 요구한다.
-/

section RingHomomorphismDefinition

variable (R S : Type*) [NonUnitalRing R] [NonUnitalRing S]
variable (f : R →ₙ+* S)

-- 준동형사상은 덧셈을 보존한다.
example (a b : R) : f (a + b) = f a + f b := by
  exact f.map_add a b

-- 준동형사상은 곱셈을 보존한다.
example (a b : R) : f (a * b) = f a * f b := by
  exact f.map_mul a b

-- 환 준동형사상은 영을 영으로 보낸다. 이는 교재 정리 3.10의 첫 성질이다.
example : f 0 = 0 := by
  exact f.map_zero

-- 동형사상의 전단사 조건을 잊으면 준동형사상을 얻는다.
example (e : R ≃+* S) : R →ₙ+* S :=
  e.toNonUnitalRingHom

end RingHomomorphismDefinition

/-!
## 3.3 정리 3.10: 환 준동형사상의 성질

환 준동형사상 `f : R → S`는 다음 성질을 만족한다.

1. `f 0 = 0`이다.
2. `f (-a) = -f a`이다.
3. `f (a - b) = f a - f b`이다.
4. `R`에 곱셈 항등원이 있고 `f`가 전사이면 `f 1`은 `S`의 곱셈 항등원이다.
5. 같은 가정에서 `u`가 `R`의 가역원이면 `f u`도 가역원이고, `u`의
   역원 `v`의 상 `f v`는 `f u`의 역원이다.

(4)에서 `S`에 항등원을 미리 가정하지 않는다. (5)의 `IsUnit` 표현에는
`S`의 `Ring` 구조가 필요하므로 별도로 가정하고, (4)에서 얻은 항등원이
그 구조의 `1`과 같음을 이용한다. 교재의 준동형사상은 `1`을 보존한다고
미리 가정하지 않으므로 `R →ₙ+* S`를 사용한다.
-/

section HomomorphismBasicProperties

variable (R S : Type*) [NonUnitalRing R] [NonUnitalRing S]
variable (f : R →ₙ+* S)

-- (1) 영의 상은 영이다.
example : f 0 = 0 := by
  exact f.map_zero

-- (2) 덧셈 역원의 상은 상의 덧셈 역원이다.
example (a : R) : f (-a) = -f a := by
  exact map_neg f a

-- (3) 준동형사상은 뺄셈을 보존한다.
example (a b : R) : f (a - b) = f a - f b := by
  exact map_sub f a b

end HomomorphismBasicProperties

section SurjectiveHomomorphismIdentity

variable (R S : Type*) [Ring R] [NonUnitalRing S]

-- (4) 전사성을 이용해 임의의 s를 f r로 나타내고 양쪽 항등원 성질을 확인한다.
theorem surjective_hom_identity (f : R →ₙ+* S) (hsurj : Function.Surjective f)
    (s : S) : f 1 * s = s ∧ s * f 1 = s := by
  obtain ⟨r, rfl⟩ := hsurj s
  constructor
  · calc
      f 1 * f r = f (1 * r) := (map_mul f 1 r).symm
      _ = f r := by rw [one_mul]
  · calc
      f r * f 1 = f (r * 1) := (map_mul f r 1).symm
      _ = f r := by rw [mul_one]

end SurjectiveHomomorphismIdentity

section SurjectiveHomomorphismUnits

variable (R S : Type*) [Ring R] [Ring S]

-- (5) v가 u의 역원이면 f v는 f u의 역원이다.
theorem surjective_hom_maps_inverse (f : R →ₙ+* S)
    (hsurj : Function.Surjective f) (u v : R)
    (huv : u * v = 1) (hvu : v * u = 1) :
    f u * f v = 1 ∧ f v * f u = 1 := by
  -- f 1은 S의 항등원이므로 S의 기존 항등원 1과 같다.
  have hone : f 1 = 1 := by
    simpa using (surjective_hom_identity R S f hsurj 1).1
  constructor
  · calc
      f u * f v = f (u * v) := (map_mul f u v).symm
      _ = 1 := by rw [huv, hone]
  · calc
      f v * f u = f (v * u) := (map_mul f v u).symm
      _ = 1 := by rw [hvu, hone]

-- 따라서 가역원의 상도 가역원이다.
theorem surjective_hom_maps_unit (f : R →ₙ+* S)
    (hsurj : Function.Surjective f) (u : R) (hu : IsUnit u) : IsUnit (f u) := by
  obtain ⟨v, huv, hvu⟩ := isUnit_iff_exists.mp hu
  obtain ⟨h1, h2⟩ := surjective_hom_maps_inverse R S f hsurj u v huv hvu
  exact isUnit_iff_exists.mpr ⟨f v, h1, h2⟩

/-
Note. 만일 준동형 사상이 전사가 아니면, 성질 (4), (5)이 성립하지 않는다.
반례) f : R -> M_2(R), f(r) = [[r,0],[0,0]] 라고 하자.
두 연산이 보존되는 준동형 사상이지만, f(1) = [[1,0],[0,0]] 은 M_2(R)의 항등원 단위행렬 I가 될 수 없다.
-/

end SurjectiveHomomorphismUnits

/-!
## 3.3 치역의 정의와 따름정리 3.11

함수 `f : R → S`의 치역(image)은 `f`의 함숫값으로 실제 얻어지는
`S`의 원소 전체이다. 즉, `s`가 치역에 속한다는 것은 어떤 `r : R`에 대해
`f r = s`라는 뜻이다. Lean에서는 `Set.range f`로 표현한다.
`f`가 전사이면 `S`의 모든 원소가 함숫값이므로 치역은 `S` 전체이다.

이때 상(치역, image)는 정의역(domain)의 모든 원소가 S에 대응된, 변환된 모습을 의미한다.

**따름정리 3.11:** 환 준동형사상 `f : R → S`의 치역은 `S`의 부분환이다.
`f 0 = 0`이므로 치역은 공집합이 아니며, `f (a - b) = f a - f b`와
`f (a * b) = f a * f b`에 의해 뺄셈과 곱셈에 대해 닫혀 있다.
따라서 정리 3.6을 적용할 수 있다.
-/

section HomomorphismImage

variable (R S : Type*) [NonUnitalRing R] [NonUnitalRing S]
variable (f : R →ₙ+* S)

-- s가 치역에 속한다는 것은 f r = s인 r이 존재한다는 뜻이다.
example (s : S) : s ∈ Set.range f ↔ ∃ r : R, f r = s := by
  rfl

-- 전사함수의 치역은 공역 전체이다.
example (hsurj : Function.Surjective f) : Set.range f = Set.univ := by
  ext s
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  exact hsurj s

-- 교재의 증명처럼 정리 3.6을 적용하여 치역의 부분환 구조를 얻는다.
theorem hom_image_is_subring :
    ∃ U : NonUnitalSubring S, (U : Set S) = Set.range f := by
  apply subring_of_sub_mul_closed S (Set.range f)
  · -- 치역에는 f 0 = 0이 있으므로 공집합이 아니다.
    exact ⟨0, ⟨0, map_zero f⟩⟩
  · -- 치역의 두 원소의 차도 원소의 차의 상이다.
    intro x y hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a - b, map_sub f a b⟩
  · -- 치역의 두 원소의 곱도 원소의 곱의 상이다.
    intro x y hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul f a b⟩

-- mathlib은 같은 치역을 부분환 구조까지 포함한 f.range로 제공한다.
example (s : S) : s ∈ f.range ↔ ∃ r : R, f r = s := by
  exact NonUnitalRingHom.mem_range

end HomomorphismImage

/-
Note. 두 환의 동형성은 사이의 동형 사상이 존재하거나 존재하지 않음을 보여야 한다.
이때 동형이라면 두 환의 성질은 보존되는데, 특정 성질이 환 -> 환으로 사상될 때 보존되지 않는다면 동형이 아니다.
-/

end CKKSLean4.Hungerford.Chapter03
