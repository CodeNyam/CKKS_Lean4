import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-!
# Hungerford 제4장: F[x]에서의 산술

체 F 위의 다항식환 F[x]에서의 산술을 정리한다.
-/

namespace CKKSLean4.Hungerford.Chapter04

/-
x의 의미
1. 방정식에서 하나의 수를 대신한다.
2. 식을 간단하게 나타내는 문제에서 하나의 수로 취급된다.
3. 함수의 규칙을 나타내는 식에서 변수로서 사용된다.
-/

/-
Overview. 체 F에서 계수를 갖는 모든 다항식을 F[x]라고 표기하고, 이는 환을 이루며, Z와 매우 유사하다.
4절에서는 F[x]와 다항식의 기약성에 대해 공부한다.
-/

/-!
## 정리 4.1: 다항식환의 존재와 계수의 유일성

교재 4.1절, 인쇄 109쪽. 환 R을 포함하고 특별한 원소 x를 갖는 환 T가
존재하여 다음이 성립한다.

1. R은 T의 부분환이다.
2. x는 R의 모든 원소와 가환한다.
3. 유한한 합 a₀ + a₁x + ⋯ + aₙxⁿ으로 표현되는 원소들은 R을 포함하는
   부분환 R[x]를 이룬다.
4. 두 다항식이 같으면 같은 차수의 계수들이 모두 같다. 높은 차수에 빠진
   계수는 0으로 간주한다.
5. 다항식이 영다항식일 필요충분조건은 모든 계수가 0인 것이다.

x는 부정원(indeterminate), aᵢ는 계수(coefficient)이다. 여기서 x는
방정식에 대입할 수를 찾는 미지수가 아니라 다항식환의 특정 원소이다.
교재의 (iv)에서 인쇄된 지수 범위에는 상수항 0도 포함해야 한다.

아래는 mathlib의 `Polynomial R`을 T와 R[x]로 택한 대응이다. 교재의 환은
곱셈 항등원을 가정하지 않지만, 여기서는 mathlib의 `Polynomial.X`와 `C`를
사용하기 위해 `[Ring R]`을 가정한다. 따라서 교재의 비단위원 환까지 포함한
존재 정리 전체를 증명한 것은 아니다. Lean에서는 R이 문자 그대로 부분집합이
아니라 단사 사상 `Polynomial.C`를 통해 상수다항식으로 들어간다.
-/

section Theorem04_01

variable (R : Type*) [Ring R]

-- 다항식환이 환이며, C가 계수를 상수다항식으로 보내는 단사 환 준동형이다.
#check (inferInstance : Ring (Polynomial R))
#check (Polynomial.C : R →+* Polynomial R)

example : Function.Injective (Polynomial.C : R → Polynomial R) :=
  Polynomial.C_injective

-- x는 계수와 가환한다. R 자체가 가환환일 필요는 없다.
example (a : R) : Polynomial.X * Polynomial.C a =
    Polynomial.C a * (Polynomial.X : Polynomial R) :=
  Polynomial.X_mul_C a

-- 모든 다항식은 0이 아닌 계수의 유한한 합으로 표현된다.
example (p : Polynomial R) :
    p = ∑ i ∈ p.support, Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
  Polynomial.as_sum_support_C_mul_X_pow p

-- 같은 계수들을 갖는다는 조건은 다항식의 같음과 동치이다.
example (p q : Polynomial R) : p = q ↔ ∀ i, p.coeff i = q.coeff i := by
  constructor
  · intro h i
    rw [h]
  · intro h
    apply AddMonoidAlgebra.ext
    ext i
    exact h i

-- (v) 영다항식일 필요충분조건은 모든 계수가 0인 것이다.
example (p : Polynomial R) : p = 0 ↔ ∀ i, p.coeff i = 0 := by
  constructor
  · intro h i
    rw [h, Polynomial.coeff_zero]
  · intro h
    apply AddMonoidAlgebra.ext
    ext i
    simpa using h i


/-
Note. 정리 4.1에서 주의할 점
정리 4.1에서 정의한 환 R[x]를 R위의 다항식(polynomial with coefficients in R)이라고 하며, 각 원소 a_i를 계수(coefficient)라고 일컫는다.
이때 원소 x를 종종 부정원(indeterminate)라고 부른다.

부정원 : 특정 값을 갖지 않는 형식적 기호. 함수의 규칙 혹은 방정식의 해가 아닌 식을 나타내기 위한 장치로서 역할함.
indeterminate : 불확정적인, 무기한의

이렇게 정의한 환 R[x]에서 주의할 점이 있다.
1. 성질 2에서 R[x]가 가환환임을 의미하지 않는다. R의 원소와 가환임을 의미한다.
2. 성질 5는 성질 4에서 b+i = 0_R인 특수한 경우이다.
3. 성질 5는 방정식처럼 해를 구해야하는 것을 의미하는게 아니다.x는 환의 특정한 원소이지 대입할 수 있는 미지수가 아니다.
-/

end Theorem04_01

/-!
## 예제 1: 계수에 따른 다항식환

교재 4.1절의 예제 1. 다항식이 어느 다항식환에 속하는지는 모든 계수가
그 환에 속하는지에 따라 결정된다.

* `3 + 5x - 7x²`의 계수는 모두 정수이므로 ℤ[x], ℚ[x], ℝ[x]에서
  각각 표현할 수 있다.
* `3 + 7.5x²`의 계수 7.5 = 15/2는 유리수이지만 정수가 아니다.
  따라서 ℚ[x]와 ℝ[x]에서는 표현할 수 있으나 ℤ[x]에서는 표현할 수 없다.
* `4.2 + 3x + √5 x⁴`의 계수 √5는 무리수이므로 ℝ[x]에서는 표현할 수
  있으나 ℚ[x]와 ℤ[x]에서는 표현할 수 없다.

계수가 0인 항은 보통 생략한다. Lean에서는 `Polynomial ℤ`, `Polynomial ℚ`,
`Polynomial ℝ`가 서로 다른 타입이므로 계수의 포함 관계를 따라 다항식을
옮길 때는 `Polynomial.map` 같은 사상을 사용한다. 아래 `#check`는 각 식이
해당 타입에서 표현됨을 보여 주며, 계수의 무리성 자체를 증명하지는 않는다.
-/

section Example04_01_1

#check (3 + 5 * Polynomial.X - 7 * Polynomial.X ^ 2 : Polynomial ℤ)
#check (3 + 5 * Polynomial.X - 7 * Polynomial.X ^ 2 : Polynomial ℚ)
#check (3 + 5 * Polynomial.X - 7 * Polynomial.X ^ 2 : Polynomial ℝ)
#check (3 + Polynomial.C (15 / 2 : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ)
#check (3 + Polynomial.C (15 / 2 : ℝ) * Polynomial.X ^ 2 : Polynomial ℝ)
#check (Polynomial.C (21 / 5 : ℝ) + 3 * Polynomial.X +
  Polynomial.C (Real.sqrt 5) * Polynomial.X ^ 4 : Polynomial ℝ)

end Example04_01_1

/-!
## 정의: 최고차항 계수와 차수

교재 4.1절, 7쪽. 다항식 `f(x) = a₀ + a₁x + ⋯ + aₙxⁿ`에서 `aₙ ≠ 0`이라고 하자.
영이 아닌 계수를 갖는 항 중 가장 큰 지수 `n`을 `f`의 차수(degree)라 하고 `deg f`로 쓴다.
그 항의 계수 `aₙ`을 최고차항 계수(leading coefficient)라 한다.

영다항식에는 영이 아닌 계수가 없으므로 교재에서는 차수와 최고차항 계수를 정의하지 않는다. mathlib은 모든 다항식에서 함수를 쓸 수 있도록 영다항식의
`degree`를 `⊥`으로, `natDegree`와 `leadingCoeff`를 각각 0으로 정한다.
따라서 `natDegree = 0`만으로는 영다항식과 영이 아닌 상수다항식을 구분할 수 없다. 영이 아닌 다항식에서는 `natDegree`가 교재의 차수이고,
`leadingCoeff`가 그 차수의 계수이다.

아래에서는 mathlib 정리가 더 일반적인 `[Semiring R]`에서도 성립한다.
교재의 항등원이 없을 수도 있는 환 전체를 다루는 것은 아니다.
-/

/-
Note. 환 R은 환 R[x]의 부분환이고, R의 원소는 R[x]에서 상수다항식으로 취급된다.
-/

section LeadingCoefficient

variable (R : Type*) [Semiring R]

#check (Polynomial.degree : Polynomial R → WithBot ℕ)
#check (Polynomial.natDegree : Polynomial R → ℕ)
#check (Polynomial.leadingCoeff : Polynomial R → R)

-- 최고차항 계수는 natDegree 위치의 계수로 정의된다.
example (p : Polynomial R) : p.leadingCoeff = p.coeff p.natDegree := rfl

-- 영이 아닌 다항식의 최고차항 계수는 영이 아니다.
example (p : Polynomial R) (hp : p ≠ 0) : p.leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr hp

-- mathlib에서 영다항식에 정한 값.
example : (0 : Polynomial R).degree = ⊥ := Polynomial.degree_zero
example : (0 : Polynomial R).natDegree = 0 := rfl
example : (0 : Polynomial R).leadingCoeff = 0 := Polynomial.leadingCoeff_zero

end LeadingCoefficient

/-!
## 예제 5: 차수와 최고차항 계수

교재 4.1절, 7쪽의 예제 5에서는 실수 계수 다항식을 살펴본다.

* `3 - x + 4x² - 7x³`의 차수는 3이고 최고차항 계수는 -7이다.
* `3 + 5x`의 차수는 1이고, `x¹²`의 차수는 12이다.
* `2 + x + 4x² - 0x³ + 0x⁵`의 차수는 2이고 최고차항 계수는 4이다.
  지수가 3이나 5인 항을 썼더라도 계수가 0이므로 차수에 영향을 주지 않는다.
-/

section Example04_01_5

open Polynomial

example : (3 - X + 4 * X ^ 2 - 7 * X ^ 3 : Polynomial ℝ).natDegree = 3 := by
  compute_degree!

example : (3 - X + 4 * X ^ 2 - 7 * X ^ 3 : Polynomial ℝ).leadingCoeff = -7 := by
  rw [Polynomial.leadingCoeff]
  have h : (3 - X + 4 * X ^ 2 - 7 * X ^ 3 : Polynomial ℝ).natDegree = 3 := by
    compute_degree!
  rw [h]
  norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_X]

example : (3 + 5 * X : Polynomial ℝ).natDegree = 1 := by
  compute_degree!

example : (X ^ 12 : Polynomial ℝ).natDegree = 12 := by
  simp

example : (2 + X + 4 * X ^ 2 - 0 * X ^ 3 + 0 * X ^ 5 : Polynomial ℝ).natDegree = 2 := by
  simp only [zero_mul, sub_zero, add_zero]
  compute_degree!

example : (2 + X + 4 * X ^ 2 - 0 * X ^ 3 + 0 * X ^ 5 : Polynomial ℝ).leadingCoeff = 4 := by
  rw [Polynomial.leadingCoeff]
  have h : (2 + X + 4 * X ^ 2 - 0 * X ^ 3 + 0 * X ^ 5 : Polynomial ℝ).natDegree = 2 := by
    simp only [zero_mul, sub_zero, add_zero]
    compute_degree!
  rw [h]
  norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_X]

end Example04_01_5

/-!
## 정리 4.2: 곱의 차수

교재 4.1절. R이 정역(integral domain)이고 f, g가 R[x]의 영이 아닌
다항식이면 `deg (f * g) = deg f + deg g`이다.

증명의 핵심은 최고차항 계수의 곱이다. f의 차수가 n, g의 차수가 m이면
곱의 n+m차 계수는 두 최고차항 계수의 곱이다. 정역에는 영인자(zero divisor)가
없으므로 이 곱은 영이 아니고, 더 높은 차수의 계수는 모두 영이다.

mathlib에서는 교재의 정역을 `[CommRing R] [IsDomain R]`으로 나타낸다.
아래에서는 영이 아닌 다항식에 대해 교재의 차수와 일치하는 `natDegree`를 쓴다.
-/

section Theorem04_02

variable (R : Type*) [CommRing R] [IsDomain R]
variable (f g : Polynomial R)

example (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).natDegree = f.natDegree + g.natDegree := by
  -- 각 최고차항 계수가 영이 아니므로 그 곱도 영이 아니다.
  have hlead : f.leadingCoeff * g.leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
      (Polynomial.leadingCoeff_ne_zero.mpr hg)
  exact Polynomial.natDegree_mul' hlead

-- 같은 결론을 직접 제공하는 mathlib 정리.
example (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).natDegree = f.natDegree + g.natDegree :=
  Polynomial.natDegree_mul hf hg

end Theorem04_02

/-!
## 따름정리 4.3: R이 정역이면, 다항식환 R[x]도 정역이다

R이 정역이면 R[x]도 정역이다. 계수환이 가환이고 항등원을 가지므로
다항식환도 그러하며, 영이 아닌 두 다항식의 최고차항 계수의 곱은 영이
아니므로 다항식환에도 영인자가 없다. mathlib은 이를 타입 클래스 인스턴스로
제공한다.
-/

section Corollary04_03

variable (R : Type*) [CommRing R] [IsDomain R]

example : IsDomain (Polynomial R) := inferInstance

example (f g : Polynomial R) (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 :=
  mul_ne_zero hf hg

end Corollary04_03

/-!
## 따름정리 4.4: 일반적인 곱의 차수 상계

환 R에 대해 f, g, f*g가 모두 영이 아니면
`deg (f * g) ≤ deg f + deg g`이다. 곱에서 나타날 수 있는 지수는
두 차수의 합을 넘지 않는다. 영인자가 있으면 최고차항 계수의 곱이
0이 되어 부등호가 엄격해질 수 있다.

mathlib의 `Polynomial.natDegree_mul_le`는 항등원이 있는 환에서 더 강하게
영 여부의 가정 없이도 성립한다. 이는 영다항식의 `natDegree`를 0으로
정한 관례 덕분이며, 교재의 차수에 적용할 때는 위의 영이 아님을 확인한다.
교재의 항등원이 없을 수도 있는 환 전체는 아래에서 다루지 않는다.
-/

section Corollary04_04

variable (R : Type*) [Ring R]
variable (f g : Polynomial R)

example (_hf : f ≠ 0) (_hg : g ≠ 0) (_hfg : f * g ≠ 0) :
    (f * g).natDegree ≤ f.natDegree + g.natDegree :=
  Polynomial.natDegree_mul_le

end Corollary04_04

/-!
## 따름정리 4.5: 다항식환의 가역원

교재 4.1절. 정역 R에서 다항식 f ∈ R[x]가 가역원(unit)일 필요충분조건은
R의 가역원 a가 존재하여 f가 상수다항식 a인 것이다. 특히 F가 체이면
F[x]의 가역원은 영이 아닌 상수다항식이다.

R이 정역이므로 영인자가 없고, R[x]의 degree 차수 정의에 의해 도출됨.

순방향: f의 곱셈 역원을 g라 하면 fg = 1이다. 정리 4.2에 의해
`deg f + deg g = deg 1 = 0`이므로 두 다항식은 상수다항식이다.
상수항의 곱이 1이므로 f의 상수항은 R의 가역원이다.
역방향: a의 역원을 b라 하면 상수다항식 C a와 C b의 곱은 1이다.

Lean의 `IsUnit`은 곱셈에 대한 역원이 존재한다는 뜻이고, `Polynomial.C a`는
a를 상수다항식으로 나타낸다. `Polynomial.isUnit_iff`는 이 동치를 제공한다.
-/

section Corollary04_05

variable (R : Type*) [CommRing R] [IsDomain R]

example (f : Polynomial R) :
    IsUnit f ↔ ∃ a : R, IsUnit a ∧ f = Polynomial.C a := by
  constructor
  · intro hf
    obtain ⟨a, ha, h⟩ := Polynomial.isUnit_iff.mp hf
    exact ⟨a, ha, h.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact Polynomial.isUnit_C.mpr ha

-- 체에서는 영이 아닌 원소가 정확히 가역원이다.
example (F : Type*) [Field F] (f : Polynomial F) :
    IsUnit f ↔ ∃ a : F, a ≠ 0 ∧ f = Polynomial.C a := by
  constructor
  · intro hf
    obtain ⟨a, ha, h⟩ := Polynomial.isUnit_iff.mp hf
    exact ⟨a, ha.ne_zero, h.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)

end Corollary04_05

/-!
## 정리 4.6: F[x]에서의 나눗셈 알고리즘

체 F와 다항식 f, g ∈ F[x]에 대해 g ≠ 0이면, 다음 조건을 만족하는
몫(quotient) q와 나머지(remainder) r이 유일하게 존재한다.

`f = g * q + r`, 그리고 `r = 0` 또는 `deg r < deg g`.

존재성의 핵심은 g의 최고차항 계수가 체에서 역원을 갖는다는 것이다.
이를 이용해 f의 최고차항을 지우는 과정을 반복하면 나머지의 차수가 줄어든다.
유일성은 두 표현을 빼면 g가 두 나머지의 차이를 나누는데, 그 차수는 g보다
작으므로 그 차이가 0이어야 한다는 사실에서 나온다.

Lean의 `degree`는 영다항식의 차수를 `⊥`으로 두므로, g ≠ 0일 때
`r.degree < g.degree` 한 조건이 교재의 두 경우를 함께 표현한다. 아래에서
`∃!`는 몫과 나머지의 순서쌍이 유일하게 존재한다는 뜻이다. mathlib의
`/`, `%`, `EuclideanDomain.div_add_mod`, `Polynomial.degree_mod_lt`와
`Polynomial.mod_eq_of_dvd_sub`를 사용한다.
-/

section Theorem04_06

variable (F : Type*) [Field F]
variable (f g : Polynomial F)

example (hg : g ≠ 0) :
    ∃! qr : Polynomial F × Polynomial F,
      f = g * qr.1 + qr.2 ∧ qr.2.degree < g.degree := by
  refine ⟨(f / g, f % g), ⟨?_, Polynomial.degree_mod_lt f hg⟩, ?_⟩
  · exact (EuclideanDomain.div_add_mod f g).symm
  · rintro ⟨q, r⟩ ⟨heq, hr⟩
    have hmod : f % g = r := by
      have hdvd : g ∣ f - r := ⟨q, by rw [heq]; ring⟩
      rw [Polynomial.mod_eq_of_dvd_sub hdvd, (Polynomial.mod_eq_self_iff hg).mpr hr]
    have hmul : g * q = g * (f / g) := by
      have hdivision := EuclideanDomain.div_add_mod f g
      rw [hmod] at hdivision
      exact add_right_cancel (heq.symm.trans hdivision.symm)
    have hq : q = f / g := mul_left_cancel₀ hg hmul
    exact Prod.ext hq hmod.symm

end Theorem04_06

/-!
## 4.2 F[x]에서 나누어지는 성질

### 정의: 나누어짐과 인수

체 F의 다항식 a, b ∈ F[x]에 대해 b ≠ 0이라고 하자. 어떤 다항식
h ∈ F[x]가 존재하여 `a = b * h`이면, a가 b로 나누어진다(divisible)고
하고 b를 a의 인수(factor)라고 한다. 이를 `b ∣ a`로 쓴다.

예를 들어 b ∣ a라는 것은 나누는 식 b에 다항식 h를 곱해서 a를 얻을 수
있다는 뜻이다. 교재의 정의는 b ≠ 0을 요구하지만, Lean의 `∣`는 이 조건을
포함하지 않는다. 따라서 Lean에서는 `0 ∣ 0`도 성립한다. 교재의 정의를
그대로 적용할 때는 b ≠ 0을 별도로 적어야 한다.

mathlib의 `dvd_def`는 나누어짐을 곱셈식의 존재로 표현한다.
-/

section DivisibilityDefinition

variable (F : Type*) [Field F]
variable (a b : Polynomial F)

-- Lean의 ∣는 존재하는 다항식 h를 통해 정의된다.
example : b ∣ a ↔ ∃ h : Polynomial F, a = b * h := dvd_def

-- 교재의 정의에서는 나누는 다항식이 0이 아니라는 조건도 함께 요구한다.
example : (b ≠ 0 ∧ b ∣ a) ↔
    (b ≠ 0 ∧ ∃ h : Polynomial F, a = b * h) := by
  rw [dvd_def]

-- Lean의 일반적인 나누어짐에는 0 ∣ 0도 포함된다.
example : (0 : Polynomial F) ∣ 0 := dvd_refl 0

end DivisibilityDefinition

/-!
## 정리 4.7: 인수의 상수 배와 차수

체 F에서 a, b ∈ F[x], b ≠ 0이고 b ∣ a라고 하자.

1. 영이 아닌 c ∈ F에 대해 cb도 a의 인수이다.
2. a ≠ 0이면 b의 차수는 a의 차수보다 작거나 같다.

(1)은 a = bh에서 `a = (cb)(c⁻¹h)`로 쓸 수 있기 때문이다. c와 b가 모두
영이 아니므로 cb도 영이 아니어서 교재의 인수 정의를 만족한다.
(2)는 a = bh에서 정리 4.2를 적용하면 `deg a = deg b + deg h`이고,
다항식의 차수는 음이 아니므로 성립한다.

교재의 (2)에는 a ≠ 0이 명시되어 있지 않지만, 교재에서는 영다항식의
차수를 정의하지 않으므로 이 가정이 필요하다. 아래에서 `natDegree`는
영이 아닌 다항식에 대해 교재의 차수와 일치한다.
-/

section Theorem04_07

variable (F : Type*) [Field F]
variable (a b : Polynomial F) (c : F)

-- 영이 아닌 상수 배도 영이 아니고 a를 나눈다.
example (hb : b ≠ 0) (hba : b ∣ a) (hc : c ≠ 0) :
    Polynomial.C c * b ≠ 0 ∧ Polynomial.C c * b ∣ a := by
  constructor
  · exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hb
  · exact (Polynomial.C_mul_dvd hc).mpr hba

-- 교재의 차수를 사용하려면 a와 b가 영이 아니어야 한다.
example (_hb : b ≠ 0) (ha : a ≠ 0) (hba : b ∣ a) :
    b.natDegree ≤ a.natDegree :=
  Polynomial.natDegree_le_of_dvd hba ha

/-
Note. 체 F 위에서 최고차항 계수가 1인 다항식을 모닉(monic)이라 한다.
-/

end Theorem04_07

/-!
## 정의: 최대공약수

적어도 하나가 영이 아닌 a, b ∈ F[x]의 최대공약수(greatest common
divisor, gcd)는 다음 조건을 만족하는 모닉 다항식 d이다.

1. d ∣ a이고 d ∣ b이다.
2. 영이 아닌 공통 인수 c에 대해 `deg c ≤ deg d`이다.

교재의 정의는 b ≠ 0으로 시작하지만 정리 4.8은 a와 b 중 적어도 하나가
영이 아닌 경우를 다룬다. 아래 정의는 정리의 범위에 맞춘다. 교재에서
인수는 영이 아니므로 차수 비교에도 c ≠ 0을 명시한다. mathlib에서는
`Polynomial.Monic`이 최고차항 계수가 1이라는 조건을 표현한다.
-/

section PolynomialGCD

variable {F : Type*} [Field F]

def IsTextbookGCD (a b d : Polynomial F) : Prop :=
  d.Monic ∧ d ∣ a ∧ d ∣ b ∧
    ∀ c : Polynomial F, c ≠ 0 → c ∣ a → c ∣ b → c.natDegree ≤ d.natDegree

/-!
## 정리 4.8: 최대공약수의 존재와 유일성

a, b 중 적어도 하나가 영이 아니면 위 정의를 만족하는 d가 유일하게 존재한다.
또한 어떤 u, v ∈ F[x]에 대해 `d = a*u + b*v`이다. 이 표현을 베주
항등식(Bézout identity)이라 한다. u와 v가 유일할 필요는 없다.

교재의 증명은 영이 아닌 일차결합 중 최소 차수인 것을 모닉으로 만든다.
나눗셈 알고리즘으로 이것이 공통 인수임을 보이고, 모든 공통 인수가 이
일차결합을 나눈다는 사실과 모닉 조건으로 최대성과 유일성을 얻는다.

아래에서는 mathlib의 유클리드 알고리즘으로 구한 gcd를 `normalize`하여
모닉으로 만든다. `EuclideanDomain.gcd_eq_gcd_ab`가 베주 표현을 제공한다.
-/

example (a b : Polynomial F) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃! d : Polynomial F, IsTextbookGCD a b d := by
  classical
  let g := EuclideanDomain.gcd a b
  have hg : g ≠ 0 := by
    intro h
    have hzero : a = 0 ∧ b = 0 := EuclideanDomain.gcd_eq_zero_iff.mp h
    exact hab.elim (fun ha => ha hzero.1) (fun hb => hb hzero.2)
  let d := normalize g
  have hdmonic : d.Monic := Polynomial.monic_normalize hg
  have hda : d ∣ a := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left a b)
  have hdb : d ∣ b := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right a b)
  have hcommon : ∀ c : Polynomial F, c ∣ a → c ∣ b → c ∣ d := by
    intro c hca hcb
    exact dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hca hcb)
  have hd : IsTextbookGCD a b d := by
    refine ⟨hdmonic, hda, hdb, ?_⟩
    intro c _ hca hcb
    exact Polynomial.natDegree_le_of_dvd (hcommon c hca hcb) hdmonic.ne_zero
  refine ⟨d, hd, ?_⟩
  intro e he
  have hed : e ∣ d := hcommon e he.2.1 he.2.2.1
  have hdeg : d.natDegree ≤ e.natDegree :=
    he.2.2.2 d hdmonic.ne_zero hda hdb
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le he.1 hdmonic hed hdeg).symm

-- 정리 4.8의 베주 표현: 같은 최대공약수에 대한 계수 u, v가 존재한다.
theorem textbookGCD_bezout (a b d : Polynomial F) (hd : IsTextbookGCD a b d)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ u v : Polynomial F, d = a * u + b * v := by
  classical
  let g := EuclideanDomain.gcd a b
  have hg : g ≠ 0 := by
    intro h
    have hzero : a = 0 ∧ b = 0 := EuclideanDomain.gcd_eq_zero_iff.mp h
    exact hab.elim (fun ha => ha hzero.1) (fun hb => hb hzero.2)
  have hgd : g ∣ d := by
    have hgn : (normalize g).Monic := Polynomial.monic_normalize hg
    have hga : normalize g ∣ a := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left a b)
    have hgb : normalize g ∣ b := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right a b)
    have hdg : d ∣ normalize g := dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hd.2.1 hd.2.2.1)
    have hdeg := hd.2.2.2 (normalize g) hgn.ne_zero hga hgb
    have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hd.1 hgn hdg hdeg
    rw [← heq]
    exact dvd_normalize_iff.mpr (dvd_refl g)
  obtain ⟨k, hk⟩ := hgd
  refine ⟨EuclideanDomain.gcdA a b * k, EuclideanDomain.gcdB a b * k, ?_⟩
  rw [hk]
  dsimp [g]
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  ring

/-!
## 따름정리 4.9: 나누어짐으로 나타낸 최대공약수

a, b 중 적어도 하나가 영이 아니고 d가 모닉이라고 하자. d가 교재의
최대공약수일 필요충분조건은 d가 a와 b의 공통 인수이고, 모든 공통
인수가 d를 나누는 것이다.

순방향은 정리 4.8의 베주 표현 `d = a*u + b*v`에서 나온다. 역방향은
공통 인수 c가 d를 나눈다는 사실과 정리 4.7의 차수 비교를 사용한다.
Lean의 나누어짐은 0도 허용하지만, 이 경우 공통 인수 0은 a와 b가 모두
0일 때만 가능하므로 여기의 가정 아래에서는 발생하지 않는다.
-/

theorem textbookGCD_iff_common_divisors (a b d : Polynomial F)
    (hab : a ≠ 0 ∨ b ≠ 0) (hmonic : d.Monic) :
    IsTextbookGCD a b d ↔
      d ∣ a ∧ d ∣ b ∧ ∀ c : Polynomial F, c ∣ a → c ∣ b → c ∣ d := by
  constructor
  · intro hd
    refine ⟨hd.2.1, hd.2.2.1, ?_⟩
    intro c hca hcb
    obtain ⟨u, v, huv⟩ := textbookGCD_bezout a b d hd hab
    rw [huv]
    exact dvd_add (dvd_mul_of_dvd_left hca u) (dvd_mul_of_dvd_left hcb v)
  · rintro ⟨hda, hdb, hcommon⟩
    refine ⟨hmonic, hda, hdb, ?_⟩
    intro c _ hca hcb
    exact Polynomial.natDegree_le_of_dvd (hcommon c hca hcb) hmonic.ne_zero

/-!
## 정리 4.10: 서로 소인 인수의 소거

최대공약수가 1인 두 다항식을 서로 소(relatively prime)라고 한다.
a, b가 서로 소이고 a ∣ b*c이면 a ∣ c이다.

베주 항등식에서 `1 = a*u + b*v`이고, 양변에 c를 곱하면
`c = a*(u*c) + (b*c)*v`이다. 오른쪽의 두 항은 모두 a로 나누어지므로
c도 a로 나누어진다. 아래 코드는 교재의 최대공약수 정의에서 출발하여
mathlib의 `IsCoprime`과 `IsCoprime.dvd_of_dvd_mul_left`를 사용한다.
-/

example (a b c : Polynomial F) (hcoprime : IsTextbookGCD a b 1)
    (hdiv : a ∣ b * c) : a ∣ c := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have hdeg := hcoprime.2.2.2 (Polynomial.X : Polynomial F)
      Polynomial.X_ne_zero (by simp [h.1]) (by simp [h.2])
    simp at hdeg
  obtain ⟨u, v, huv⟩ := textbookGCD_bezout a b 1 hcoprime hab
  have hc : IsCoprime a b := ⟨u, v, by simpa [mul_comm] using huv.symm⟩
  exact hc.dvd_of_dvd_mul_left hdiv

end PolynomialGCD

/-!
## 4.3 기약 다항식과 인수분해의 유일성

### 정의: 연관자와 기약 다항식

체 F 위의 다항식 f, g에 대해 `f = g * u`인 가역원 u가 존재하면 f와 g를
연관자(associate)라고 한다.
F[x]의 가역원은 영이 아닌 상수다항식이므로,이는 영이 아닌 c ∈ F에 대해
`f = Polynomial.C c * g`로 쓸 수 있다는 뜻이다.
F[x]dptj f(x)와 g(x)가 연관자일 필요충분조건은 영이 아닌 어떤 상수 c ∈ F가 존재하여 `f(x) = c * g(x)`이다.

상수가 아닌 다항식 p의 모든 인수가 p의 연관자 또는 영이 아닌 상수일 때
p를 기약(irreducible)이라고 한다. 상수가 아닌 다항식이 기약이 아니면
가약(reducible)이라고 한다. 이 정의에서 영다항식과 상수다항식은 제외된다.

mathlib의 `Associated`는 연관 관계를, `Irreducible`은 다음 조건을 표현한다.

* p는 가역원이 아니다.
* `p = f * g`인 모든 인수분해에서 f 또는 g는 가역원이다.

체 위에서 이 조건은 교재의 인수에 관한 정의와 같다. f가 가역원이 아니면
g가 가역원이므로 f는 p의 연관자이다. 반대로 p의 인수가 가역원이거나
p의 연관자이면 인수분해의 두 인수 중 하나는 가역원이다. F[x]는 정역이므로
mathlib의 기약 다항식도 영이 아니다. mathlib의 일반적인 정의 자체에는
0이 아니라는 조건이 별도로 들어 있지 않다.
-/

section IrreducibleDefinition

variable (F : Type*) [Field F]
variable (p f g : Polynomial F)

#check (Associated f g)
#check (Irreducible p)

-- mathlib의 정의: 가역원이 아니고, 인수분해하면 적어도 한 인수가 가역원이다.
example : Irreducible p ↔
    ¬ IsUnit p ∧ ∀ ⦃f g : Polynomial F⦄, p = f * g → IsUnit f ∨ IsUnit g :=
  irreducible_iff

-- 다항식환은 정역이므로 기약 다항식은 영이 아니다.
example (hp : Irreducible p) : p ≠ 0 := hp.ne_zero

-- 교재의 ‘영이 아닌 상수’와 mathlib의 가역원은 체 위에서 같다.
example : IsUnit f ↔ ∃ c : F, c ≠ 0 ∧ f = Polynomial.C c := by
  constructor
  · intro hf
    obtain ⟨c, hc, h⟩ := Polynomial.isUnit_iff.mp hf
    exact ⟨c, hc.ne_zero, h.symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)

end IrreducibleDefinition

/-!
## 정리 4.11: 가약성과 더 낮은 차수의 인수분해

체 F 위의 상수가 아닌 다항식 p는 가약일 필요충분조건으로 p보다 차수가
모두 작은 두 다항식의 곱 `p = f * g`로 나타낼 수 있다.

교재의 정리 문장에는 p ≠ 0이라고 적혀 있지만, 앞서 가약은 상수가 아닌
다항식에 대해서만 정의했다. 따라서 영이 아닌 상수까지 포함하면 명제가
성립하지 않는다. 아래에서는 `0 < p.natDegree`로 상수가 아니라는 조건을
명시한다. p ≠ 0도 함께 적어 교재의 가정을 드러낸다.

증명의 핵심은 `deg p = deg f + deg g`이다. 두 인수가 가역원이 아니면
둘 다 양의 차수를 가져 p보다 차수가 작다. 역으로 인수의 차수가 p보다
작으면 두 인수는 모두 가역원이 아니므로 p는 기약일 수 없다.
-/

/-
Note. 다항식이 어떤 체 위에서 정의되냐에 따라서 기약성이 달라진다.
Ex. x^2+2는 Q[x] 위에서 기약이지만, C[x] 위에서는 가약이 된다.
-/

section Theorem04_11

variable {F : Type*} [Field F]

-- 영이 아닌 비가역 다항식은 양의 차수를 갖는다.
private theorem positive_degree_of_nonunit (f : Polynomial F) (hf : f ≠ 0)
    (hu : ¬ IsUnit f) : 0 < f.natDegree := by
  by_contra h
  have hz : f.natDegree = 0 := Nat.eq_zero_of_not_pos h
  have hc : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hz
  have hcoeff : f.coeff 0 ≠ 0 := by
    intro hzero
    apply hf
    rw [hc, hzero, map_zero]
  apply hu
  rw [hc]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcoeff)

example (p : Polynomial F) (hp : p ≠ 0) (hpos : 0 < p.natDegree) :
    ¬ Irreducible p ↔ ∃ f g : Polynomial F,
      p = f * g ∧ f.natDegree < p.natDegree ∧ g.natDegree < p.natDegree := by
  constructor
  · intro hirr
    have hunit : ¬ IsUnit p := Polynomial.not_isUnit_of_natDegree_pos p hpos
    rcases (irreducible_or_factor hunit).resolve_left hirr with ⟨f, g, hfu, hgu, heq⟩
    have hf : f ≠ 0 := by intro h; apply hp; rw [heq, h, zero_mul]
    have hg : g ≠ 0 := by intro h; apply hp; rw [heq, h, mul_zero]
    have hfd := positive_degree_of_nonunit f hf hfu
    have hgd := positive_degree_of_nonunit g hg hgu
    have hdegree : p.natDegree = f.natDegree + g.natDegree := by
      rw [heq, Polynomial.natDegree_mul hf hg]
    exact ⟨f, g, heq, by omega, by omega⟩
  · rintro ⟨f, g, heq, hfd, hgd⟩ hirr
    have hfu : ¬ IsUnit f := by
      intro hu
      have hz := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hg : g ≠ 0 := by intro h; apply hp; rw [heq, h, mul_zero]
      have hf : f ≠ 0 := hu.ne_zero
      have he : p.natDegree = f.natDegree + g.natDegree := by
        rw [heq, Polynomial.natDegree_mul hf hg]
      omega
    have hgu : ¬ IsUnit g := by
      intro hu
      have hz := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hf : f ≠ 0 := by intro h; apply hp; rw [heq, h, zero_mul]
      have hg : g ≠ 0 := hu.ne_zero
      have he : p.natDegree = f.natDegree + g.natDegree := by
        rw [heq, Polynomial.natDegree_mul hf hg]
      omega
    exact (hirr.isUnit_or_isUnit heq).elim hfu hgu

end Theorem04_11

/-!
## 정리 4.12: 기약성과 소인수 성질

체 F 위의 상수가 아닌 다항식 p에 대해 다음은 동치이다.

1. p는 기약이다.
2. p ∣ b*c이면 p ∣ b 또는 p ∣ c이다. - p(x)가 b(x) 혹은 c(x)의 인자가 된다.
3. p = r*s이면 r 또는 s는 영이 아닌 상수다항식이다. - p가 기약이므로 r(x) 혹은 s(x)가 상수다항식이 된다.

(1) ⇒ (2)는 F[x]의 기약원과 소원(prime element)이 같다는 성질이다.
(2) ⇒ (3)은 p = r*s에 적용하고 p ≠ 0을 이용해 소거한다.
(3) ⇒ (1)은 상수가 아닌 p가 가역원이 아니라는 사실과 기약의 정의에서
나온다. 아래에서는 (3)의 ‘영이 아닌 상수’를 `IsUnit`으로 표현한다.
체 위에서 두 표현은 따름정리 4.5에 의해 동치이다.
-/

section Theorem04_12

variable {F : Type*} [Field F]

example (p : Polynomial F) (hp : p ≠ 0) (hpos : 0 < p.natDegree) :
    (Irreducible p ↔ ∀ b c : Polynomial F, p ∣ b * c → p ∣ b ∨ p ∣ c) ∧
    (Irreducible p ↔ ∀ r s : Polynomial F, p = r * s → IsUnit r ∨ IsUnit s) := by
  have hunit : ¬ IsUnit p := Polynomial.not_isUnit_of_natDegree_pos p hpos
  constructor
  · constructor
    · intro hirr b c h
      exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).dvd_mul.mp h
    · intro h
      apply UniqueFactorizationMonoid.irreducible_iff_prime.mpr
      exact ⟨hp, hunit, h⟩
  · exact irreducible_iff.trans (and_iff_right hunit)

end Theorem04_12

/-!
## 따름정리 4.13: 기약 다항식이 유한 곱을 나눌 때

체 F 위의 기약 다항식 p(x)와 a₁(x), ..., aₙ(x) ∈ F[x]에 대해

`p(x) ∣ a₁(x)a₂(x)⋯aₙ(x)  ⇒  ∃ i ∈ {1, ..., n}, p(x) ∣ aᵢ(x)`.

정리 4.12의 두 인수에 대한 성질을 인수의 개수에 따라 반복한다.
빈 곱은 1이고 기약 다항식은 가역원이 아니므로 빈 곱을 나눌 수 없다.

Lean에서는 순서를 무시하되 같은 인수의 반복은 기록하는 `Multiset`으로
유한 곱을 나타낸다.
-/

section Corollary04_13

variable {F : Type*} [Field F]

example (p : Polynomial F) (hp : Irreducible p) (factors : Multiset (Polynomial F))
    (hdiv : p ∣ factors.prod) : ∃ a ∈ factors, p ∣ a := by
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  induction factors using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero] at hdiv
    exact (hp.not_isUnit (isUnit_of_dvd_one hdiv)).elim
  | @cons a rest ih =>
    rw [Multiset.prod_cons] at hdiv
    rcases hprime.dvd_mul.mp hdiv with ha | hrest
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · obtain ⟨b, hb, hpb⟩ := ih hrest
      exact ⟨b, Multiset.mem_cons_of_mem hb, hpb⟩

end Corollary04_13

/-!
## 정리 4.14: 기약 인수분해의 존재와 유일성

체 F 위의 상수가 아닌 다항식 f(x)에 대해 기약 다항식
p₁(x), ..., pᵣ(x)가 존재하여

`f(x) = p₁(x)p₂(x)⋯pᵣ(x)`,  `r ≥ 1`.

또한 각 pᵢ(x)와 qⱼ(x)가 기약이고

`f(x) = p₁(x)p₂(x)⋯pᵣ(x) = q₁(x)q₂(x)⋯qₛ(x)`

이면 `r = s`이고, qⱼ(x)를 재배열하면 모든 `i = 1, ..., r`에 대해
`pᵢ(x)`와 `qᵢ(x)`는 연관자이다. 같은 인수가 여러 번 나타나는 경우에도 횟수를
포함해 비교한다.

존재성은 차수에 관한 귀납법으로, 유일성은 따름정리 4.13을 사용해 한쪽의
기약 인수가 다른 쪽의 기약 인수 하나를 나누고 그 둘이 연관자임을 보인 뒤
반복하여 얻는다. 아래에서는 mathlib의 유일인수분해 정리를 사용한다.
`Multiset.Rel Associated`는 순서를 무시하면서 인수들을 연관자끼리 일대일로
대응한다. `factors.prod = f`이므로 별도의 상수 인자가 남지 않는다.
-/

section Theorem04_14

variable {F : Type*} [Field F]

-- 상수가 아닌 다항식은 하나 이상의 기약 다항식의 곱이다.
example (f : Polynomial F) (hf : f ≠ 0) (hpos : 0 < f.natDegree) :
    ∃ factors : Multiset (Polynomial F),
      (∀ p ∈ factors, Irreducible p) ∧ factors.prod = f ∧ factors ≠ 0 := by
  exact (WfDvdMonoid.not_isUnit_iff_exists_factors_eq f hf).mp
    (Polynomial.not_isUnit_of_natDegree_pos f hpos)

-- 두 인수분해는 연관자와 순서를 제외하고 같고, 인수의 개수도 같다.
example (ps qs : Multiset (Polynomial F))
    (hp : ∀ p ∈ ps, Irreducible p) (hq : ∀ q ∈ qs, Irreducible q)
    (heq : ps.prod = qs.prod) :
    Multiset.Rel Associated ps qs ∧ ps.card = qs.card := by
  have hrel : Multiset.Rel Associated ps qs :=
    UniqueFactorizationMonoid.factors_unique hp hq (heq ▸ Associated.refl _)
  exact ⟨hrel, Multiset.card_eq_card_of_rel hrel⟩

end Theorem04_14

/-!
## 4.4 다항함수, 근과 가약성

Note. 임의의 r in R, f(r) = a_n * r^n + ... + a_1 * r + a_0 으로 정의된 함수 f : R -> R을 다항함수(polynomial function)이라고 한다.

### 정의: 다항식의 근과 영

가환환 R과 다항식 `f(x) = aₙxⁿ + ⋯ + a₁x + a₀ ∈ R[x]`에 대해,
`a ∈ R`이 다음 조건을 만족하면 a를 f(x)의 근(root) 또는 영(zero)이라고 한다.

`f(a) = aₙaⁿ + ⋯ + a₁a + a₀ = 0_R`.

f(x)는 형식적인 다항식이고, `f(a)`는 a를 대입하여 얻은 R의 원소이다.
각 `a ∈ R`을 `f(a)`로 보내는 함수 `R → R`을 f(x)가 유도하는
다항함수(polynomial function)라고 한다. 서로 다른 다항식이 같은 함수를
유도할 수도 있으므로 다항식 자체와 그 함수를 구분한다.

Lean의 `f.eval a`는 f(a)이고, `f.IsRoot a`는 `f.eval a = 0`이라는 명제이다.
여기서는 교재처럼 계수환 R 안에서 근을 찾는다. 영다항식의 근은 R의 모든
원소이다. `IsRoot`의 정의에는 다항식이 영이 아니라는 조건이 없다.
-/

section PolynomialRootsDefinition

variable (R : Type*) [CommRing R]
variable (f : Polynomial R) (a : R)

-- 다항식 f(x)가 유도하는 함수: a ↦ f(a).
#check (fun a : R => f.eval a)

-- a가 f(x)의 근이라는 것은 f(a) = 0이라는 뜻이다.
example : f.IsRoot a ↔ f.eval a = 0 := Iff.rfl

-- 영다항식은 R의 모든 원소를 근으로 갖는다.
example : (0 : Polynomial R).IsRoot a := by
  simp [Polynomial.IsRoot]

end PolynomialRootsDefinition

/-!
## 정리 4.15: 나머지정리

체 F, 다항식 `f(x) ∈ F[x]`, 원소 `a ∈ F`에 대해 f(x)를 `x - a`로
나눈 나머지는 상수다항식 `f(a)`이다(remainder theorem). 즉,

`f(x) = (x - a)q(x) + f(a)`.

나눗셈 알고리즘에서 나머지는 0이거나 차수가 1보다 작으므로 상수다항식
`c`이다. 위 식의 x에 a를 대입하면 `f(a) = (a - a)q(a) + c = c`이다.

Lean에서는 `f.eval a`가 F의 원소인 반면, 나머지 `f % (X - C a)`는
`Polynomial F`의 원소이다. 따라서 `Polynomial.C`로 대입값을
상수다항식으로 바꾸어 비교한다. mathlib의 대응 정리는
`Polynomial.mod_X_sub_C_eq_C_eval`이다.
-/

section Theorem04_15

variable (F : Type*) [Field F]
variable (f : Polynomial F) (a : F)

-- f(x)를 x-a로 나눈 나머지는 상수다항식 f(a)이다.
example : f % (Polynomial.X - Polynomial.C a) = Polynomial.C (f.eval a) :=
  Polynomial.mod_X_sub_C_eq_C_eval f a

-- 몫 q(x)를 명시하면 교재의 나눗셈식이 된다.
example : ∃ q : Polynomial F,
    f = (Polynomial.X - Polynomial.C a) * q + Polynomial.C (f.eval a) := by
  refine ⟨f / (Polynomial.X - Polynomial.C a), ?_⟩
  have h := EuclideanDomain.div_add_mod f (Polynomial.X - Polynomial.C a)
  rw [Polynomial.mod_X_sub_C_eq_C_eval] at h
  exact h.symm

end Theorem04_15

/-!
## 정리 4.16: 인수정리

체 F, 다항식 `f(x) ∈ F[x]`, 원소 `a ∈ F`에 대해 다음이 성립한다
(factor theorem).

`a가 f(x)의 근이다  ↔  (x - a) ∣ f(x)`.

순방향: `f(a) = 0`이면 나머지정리의 식
`f(x) = (x - a)q(x) + f(a)`에서 나머지가 0이므로 `x - a`는 인수이다.
역방향: `f(x) = (x - a)q(x)`에 a를 대입하면 `f(a) = 0`이다.

Lean에서는 `f.IsRoot a`가 `f(a) = 0`이고, `Polynomial.X - Polynomial.C a`가
`x - a`이다. mathlib의 `Polynomial.dvd_iff_isRoot`는 두 조건을 반대 순서로
나타내므로 `.symm`으로 방향을 바꾼다.
-/

section Theorem04_16

variable (F : Type*) [Field F]
variable (f : Polynomial F) (a : F)

example : f.IsRoot a ↔ Polynomial.X - Polynomial.C a ∣ f :=
  Polynomial.dvd_iff_isRoot.symm

end Theorem04_16

/-!
## 따름정리 4.17: 다항식의 근의 개수

체 F와 영이 아닌 n차 다항식 `f(x) ∈ F[x]`에 대해

`|{a ∈ F : f(a) = 0}| ≤ n`.

인수정리로 근 a마다 일차 인수 `x - a`를 얻는다. 서로 다른 근들을
차례로 인수로 분리하면 일차 인수의 개수는 `deg f(x) = n`을 넘지 못한다.

mathlib의 `f.roots`는 근을 중복도까지 기록하는 다중집합이다. `toFinset`은
중복을 제거하므로 교재의 서로 다른 근의 개수를 나타낸다. `f ≠ 0`이 있어야
`f.roots`의 원소가 정확히 f(x)의 근과 대응한다. 영다항식은 별도 규약으로
`roots = 0`이지만 실제로는 F의 모든 원소를 근으로 갖는다.
-/

section Corollary04_17

variable {F : Type*} [Field F]

open Classical in
example (f : Polynomial F) (hf : f ≠ 0) :
    (∀ a : F, a ∈ f.roots.toFinset ↔ f.IsRoot a) ∧
      f.roots.toFinset.card ≤ f.natDegree := by
  classical
  constructor
  · intro a
    simpa using (Polynomial.mem_roots hf (a := a))
  · exact (Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f)

end Corollary04_17

/-!
## 따름정리 4.18: 차수가 2 이상인 기약 다항식의 근

체 F와 `f(x) ∈ F[x]`에 대해

`deg f(x) ≥ 2 ∧ f(x)가 기약  ⇒  ∀ a ∈ F, f(a) ≠ 0`.

근 a가 있으면 인수정리에 따라 `x - a`가 f(x)의 인수이다. 차수가 2 이상이면
이 일차 인수는 상수도 f(x)의 연관자도 아니므로 기약성에 모순된다.
역은 일반적으로 성립하지 않는다. 예를 들어 `f(x) = (x² + 1)² ∈ ℚ[x]`는
ℚ에서 근이 없지만 두 비상수 다항식의 곱이므로 가약이다.
-/

section Corollary04_18

variable {F : Type*} [Field F]

example (f : Polynomial F) (hdeg : 2 ≤ f.natDegree) (hirr : Irreducible f) :
    ∀ a : F, ¬ f.IsRoot a := by
  apply (Polynomial.roots_eq_zero_iff_not_isRoot hirr.ne_zero).mp
  exact Polynomial.roots_eq_zero_of_irreducible_of_natDegree_ne_one hirr (by omega)

end Corollary04_18

/-!
## 따름정리 4.19: 이차·삼차 다항식의 기약성

체 F와 `f(x) ∈ F[x]`에 대해

`(deg f(x) = 2 ∨ deg f(x) = 3)  ⇒
 (f(x)가 기약  ↔  ∀ a ∈ F, f(a) ≠ 0)`.

순방향은 따름정리 4.18이다. 역방향은 f(x)가 가약이면 차수의 합이 2 또는
3인 두 비상수 인수 중 하나가 일차이고, 체 위의 일차 다항식은 근을 갖는다는
사실을 사용한다. 4.18의 역이 임의 차수에서 성립하는 것은 아니다.
-/

section Corollary04_19

variable {F : Type*} [Field F]

example (f : Polynomial F) (hdeg : f.natDegree = 2 ∨ f.natDegree = 3) :
    Irreducible f ↔ ∀ a : F, ¬ f.IsRoot a := by
  have hlo : 2 ≤ f.natDegree := by omega
  have hhi : f.natDegree ≤ 3 := by omega
  have hf : f ≠ 0 := by intro h; simp [h] at hlo
  exact (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three hlo hhi).trans
    (Polynomial.roots_eq_zero_iff_not_isRoot hf)

end Corollary04_19

/-!
## 따름정리 4.20: 무한체에서 다항식과 다항함수

무한체 F와 `f(x), g(x) ∈ F[x]`에 대해

`(∀ a ∈ F, f(a) = g(a))  ↔  f(x) = g(x)`.

순방향에서 모든 a ∈ F는 `f(x) - g(x)`의 근이다. F가 무한인데 영이 아닌
다항식의 근은 따름정리 4.17에 따라 유한하므로 `f(x) - g(x) = 0`이다.
역방향은 같은 다항식에 같은 원소를 대입하면 값이 같다는 사실이다.
유한체에서는 서로 다른 다항식이 같은 함수를 유도할 수 있다.
-/

section Corollary04_20

variable {F : Type*} [Field F] [Infinite F]

example (f g : Polynomial F) : (∀ a : F, f.eval a = g.eval a) ↔ f = g := by
  constructor
  · intro h
    apply Polynomial.eq_of_infinite_eval_eq
    have hall : {a : F | f.eval a = g.eval a} = Set.univ := by
      ext a
      simp [h a]
    rw [hall]
    exact Set.infinite_univ
  · intro h a
    rw [h]

end Corollary04_20

/-!
## 4.5 ℚ[x]에서의 기약성

Overview. Q[x]에서 인수분해 문제를 Z[x]에서 인수분해 문제로 축소시켜 볼 수 있다.
그러면 기초 정수론을 이용해 정수 계수를 갖는 다항식의 기약성을 조사하면 된다.
4.5절은 제 11, 12, 15장에서 이용되고, 나머지 4장의 절과 독립적이다.

Note. 4.5절을 들어가기 전 다음 사실을 숙지하고 가자.
"f(x) ∈ ℚ[x]이면 영이 아닌 어떤 정수 c에 대해 cf(x) 는 정수 계수 다항식이다."

### 정리 4.21: 유리근판정법

정수 계수 다항식 `f(x) = aₙxⁿ + ⋯ + a₁x + a₀ ∈ ℤ[x]`와 기약 분수
`r/s ∈ ℚ`에 대해 `r ≠ 0`, `s ≠ 0`이고 `f(r/s) = 0`이면

`r ∣ a₀`  그리고  `s ∣ aₙ`.

여기서 `aₙ`은 f(x)의 최고차항 계수이다. 두 조건은 유리근의 필요조건이므로
후보를 찾은 후에는 실제로 f(r/s) = 0인지 대입해 확인해야 한다.

증명에서는 `f(r/s) = 0`에 `sⁿ`을 곱하여 정수만 남긴다. 항을 정리하면
`r ∣ a₀sⁿ`, `s ∣ aₙrⁿ`이다. r과 s가 서로 소이므로 각각 `r ∣ a₀`,
`s ∣ aₙ`을 얻는다.

Lean에서 `f : Polynomial ℤ`이고 `q : ℚ`이므로 정수 계수를 유리수로 옮겨
평가한 값은 `aeval q f`이다. `IsFractionRing.num ℤ q`와
`IsFractionRing.den ℤ q`는 기약 표현의 분자와 영이 아닌 분모이며,
선택된 부호는 교재의 표현과 다를 수 있지만 정수의 나누어짐에는 영향을
주지 않는다. mathlib의 `num_dvd_of_is_root`, `den_dvd_of_is_root`는
교재와 달리 분자가 0인 경우에도 성립한다.
-/

section Theorem04_21

variable (f : Polynomial ℤ) (q : ℚ)

example (hroot : Polynomial.aeval q f = 0) :
    IsFractionRing.num ℤ q ∣ f.coeff 0 ∧
      (IsFractionRing.den ℤ q : ℤ) ∣ f.leadingCoeff := by
  exact ⟨num_dvd_of_is_root hroot, den_dvd_of_is_root hroot⟩

end Theorem04_21

/-!
### 보조정리 4.22: 곱의 계수들의 공약수

`f(x), g(x), h(x) ∈ ℤ[x]`, 소수 `p ∈ ℕ`에 대해

`f(x) = g(x)h(x) ∧ (∀ i, p ∣ coeffᵢ(f(x)))`
`⇒ (∀ i, p ∣ coeffᵢ(g(x))) ∨ (∀ i, p ∣ coeffᵢ(h(x)))`.

`coeffᵢ(f(x))`는 f(x)의 xⁱ 계수이다. 교재의 증명에서는 p로 나누어지지
않는 g(x), h(x)의 첫 계수 bᵣ, cₜ를 택해 곱의 (r+t)차 계수를 살핀다.
다른 항들은 p로 나누어지므로 `p ∣ bᵣcₜ`이고, p가 소수이므로 두 계수 중
하나가 p로 나누어져 선택에 모순된다.

아래 증명은 mathlib의 `Polynomial.content`를 사용한다. content는 계수들의
최대공약수이며, `Polynomial.content_mul`은 곱의 content가 두 content의
곱임을 보장한다. 모든 계수가 p로 나누어진다는 조건과 상수다항식 `C p`가
다항식을 나눈다는 조건은 `Polynomial.C_dvd_iff_dvd_coeff`로 연결한다.
-/

section Lemma04_22

variable (f g h : Polynomial ℤ) (p : ℕ)

example (hp : p.Prime) (hfg : f = g * h)
    (hcoeff : ∀ i, (p : ℤ) ∣ f.coeff i) :
    (∀ i, (p : ℤ) ∣ g.coeff i) ∨ (∀ i, (p : ℤ) ∣ h.coeff i) := by
  have hcontent : (p : ℤ) ∣ g.content * h.content := by
    have hdiv : Polynomial.C (p : ℤ) ∣ f :=
      (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hcoeff
    have hdivcontent : (p : ℤ) ∣ f.content :=
      Polynomial.dvd_content_iff_C_dvd.mpr hdiv
    simpa [hfg, Polynomial.content_mul] using hdivcontent
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hcontent with hg | hh
  · left
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp
      (Polynomial.dvd_content_iff_C_dvd.mp hg)
  · right
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp
      (Polynomial.dvd_content_iff_C_dvd.mp hh)

end Lemma04_22

/-!
### 정리 4.23: ℚ[x]와 ℤ[x]에서의 인수분해

영이 아닌 `f(x) ∈ ℤ[x]`와 자연수 m, n에 대해

`f(x) = g(x)h(x)` in `ℚ[x]`, `deg g(x) = m`, `deg h(x) = n`

일 필요충분조건은 어떤 `G(x), H(x) ∈ ℤ[x]`에 대해

`f(x) = G(x)H(x)`, `deg G(x) = m`, `deg H(x) = n`

인 것이다. 유리수 계수로 볼 때는 정수 계수를 ℚ에 포함시킨다. 차수를
사용하므로 인수들은 영이 아니다.

ℤ[x]에서 ℚ[x]로 가는 방향은 계수의 포함사상으로 옮긴다. 역방향은
g(x), h(x)의 분모를 없앤 뒤 보조정리 4.22를 이용해 곱에 생긴 정수의
소인수를 제거한다. 이 과정에서 인수들의 차수는 보존된다.

아래 Lean 코드는 정수 인수분해에서 유리수 인수분해로 가는 방향을 보인다.
역방향의 차수 보존 인수분해는 아직 Lean으로 증명하지 않았다.
-/

section Theorem04_23

example (f G H : Polynomial ℤ) (m n : ℕ) (heq : f = G * H)
    (hm : G.natDegree = m) (hn : H.natDegree = n) :
    ∃ g h : Polynomial ℚ,
      f.map (Int.castRingHom ℚ) = g * h ∧ g.natDegree = m ∧ h.natDegree = n := by
  refine ⟨G.map (Int.castRingHom ℚ), H.map (Int.castRingHom ℚ), ?_, ?_, ?_⟩
  · rw [heq, Polynomial.map_mul]
  · rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective ((↑) : ℤ → ℚ)), hm]
  · rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective ((↑) : ℤ → ℚ)), hn]

end Theorem04_23

/-!
### 예제 3: `f(x) = x⁴ - 5x² + 1`의 기약성

`f(x) = x⁴ - 5x² + 1 ∈ ℚ[x]`는 기약이다.

유리근판정법에 의한 근의 후보는 ±1뿐이고 `f(1) = f(-1) = -3`이므로
일차 인수는 없다. 가약이라면 정리 4.23을 이용하여 ℤ[x]에서 두 모닉
이차 다항식의 곱으로 쓸 수 있다. 즉 어떤 `a, b, c, d ∈ ℤ`에 대해

`f(x) = (x² + ax + b)(x² + cx + d)`.

계수를 비교하면 `a + c = 0`, `ac + b + d = -5`, `bc + ad = 0`,
`bd = 1`이다. `bd = 1`에서 `b = d = 1` 또는 `b = d = -1`이다.
따라서 각각 `c² = 7` 또는 `c² = 3`이 되어 정수 c가 존재하지 않는다.
그러므로 이차 인수분해도 불가능하다.

아래는 예제의 계수 비교에 쓰는 전개와 두 후보의 대입을 확인한다.
ℚ[x]에서의 기약성 전체는 아직 Lean으로 증명하지 않았다.
-/

section Example04_05_3

open Polynomial

example (a b c d : ℤ) :
    ((X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) : Polynomial ℤ) =
      X ^ 4 + C (a + c) * X ^ 3 + C (a * c + b + d) * X ^ 2 +
        C (b * c + a * d) * X + C (b * d) := by
  simp only [map_add, map_mul]
  ring

example : (X ^ 4 - 5 * X ^ 2 + 1 : Polynomial ℚ).eval 1 = -3 ∧
    (X ^ 4 - 5 * X ^ 2 + 1 : Polynomial ℚ).eval (-1) = -3 := by
  norm_num

end Example04_05_3

/-!
### 정리 4.24: 아이젠스테인 판정법

상수가 아닌 `f(x) = aₙxⁿ + ⋯ + a₁x + a₀ ∈ ℤ[x]`와 소수 p에 대해

`(∀ i < n, p ∣ aᵢ) ∧ p ∤ aₙ ∧ p² ∤ a₀`
`⇒ f(x)는 ℚ[x]에서 기약이다`.

증명은 ℚ[x]에서 가약이라고 가정하고 정리 4.23으로 정수 계수의 두
비상수 인수로 옮긴 뒤, 각 계수의 p에 대한 나누어짐을 비교하여 모순을
얻는다. 이 조건들은 기약성의 충분조건이다.

mathlib의 `Polynomial.irreducible_of_eisenstein_criterion`은 ℤ[x]에서의
기약성을 위해 원시 다항식(`IsPrimitive`: 계수들의 공약수가 가역원뿐인
다항식)이라는 조건을 요구한다. 교재는 이 조건을 요구하지 않는다. 아래는
원시 다항식인 경우를 형식화한 것이며, 일반적인 교재 명제 전체의 Lean
증명은 아직 완성하지 않았다. 원시성 없이 f(x)가 ℤ[x]에서 기약이라고
주장할 수는 없다.
-/

section Theorem04_24

example (f : Polynomial ℤ) (p : ℕ) (hp : p.Prime)
    (hpos : 0 < f.natDegree) (hprimitive : f.IsPrimitive)
    (hlead : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hcoeff : ∀ i, i < f.natDegree → (p : ℤ) ∣ f.coeff i)
    (hconst : ¬ (p : ℤ) ^ 2 ∣ f.coeff 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP : P.IsPrime := (Ideal.span_singleton_prime hpz.ne_zero).mpr hpz
  have hleadP : f.leadingCoeff ∉ P := by
    simpa [P, Ideal.mem_span_singleton] using hlead
  have hcoeffP : ∀ i : ℕ, (i : WithBot ℕ) < f.degree → f.coeff i ∈ P := by
    intro i hi
    apply Ideal.mem_span_singleton.mpr
    exact hcoeff i (Polynomial.coe_lt_degree.mp hi)
  have hconstP : f.coeff 0 ∉ P ^ 2 := by
    simpa [P, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hconst
  have hirr : Irreducible f := Polynomial.irreducible_of_eisenstein_criterion
    hP hleadP hcoeffP (Polynomial.natDegree_pos_iff_degree_pos.mp hpos) hconstP hprimitive
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprimitive).mp hirr

end Theorem04_24

/-!
### 정리 4.25: 소수에 의한 축약 판정법

`f(x) = aₙxⁿ + ⋯ + a₀ ∈ ℤ[x]`와 소수 p에 대해 계수를 p로 축약한
`f̄(x) ∈ (ℤ/pℤ)[x]`를 생각하자. 다음이 성립한다.

`p ∤ aₙ ∧ f̄(x)가 (ℤ/pℤ)[x]에서 기약  ⇒  f(x)가 ℚ[x]에서 기약`.

최고차항 계수가 0으로 축약되지 않으므로 `deg f̄(x) = deg f(x)`이다.
f(x)가 ℚ[x]에서 가약이면 정리 4.23으로 정수 계수의 두 비상수 인수의
곱으로 옮길 수 있고, 그 두 인수의 최고차항 계수도 p로 나누어지지 않는다.
축약 후에도 두 인수는 비상수이므로 f̄(x)의 기약성과 모순이다.
역은 일반적으로 성립하지 않는다.

아래 Lean 코드는 f(x)가 모닉인 경우를 증명한다. 모닉이면 최고차항 계수는
1이므로 p에 대한 조건이 자동으로 성립한다. 일반적인 최고차항 계수에 대한
교재 명제는 아직 Lean으로 증명하지 않았다.
-/

section Theorem04_25

example (f : Polynomial ℤ) (p : ℕ) [Fact p.Prime] (hf : f.Monic)
    (hmod : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hirr : Irreducible f :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f hf hmod
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp hirr

end Theorem04_25


/-!
### 예제 6: mod 2 축약을 이용한 기약성

교재 4.5절 예제 6. `f(x) = x⁵ + 8x⁴ + 3x² + 4x + 7 ∈ ℤ[x]`를
2로 축약하면 `f̄(x) = x⁵ + x² + 1 ∈ (ℤ/2ℤ)[x]`이다.
`f̄(0) = f̄(1) = 1`이므로 근이 없고, 따라서 일차 인수도 없다.

이차 인수를 조사한다. ℤ/2ℤ에서 모닉 이차 다항식은 네 개이다.
`x²`, `x² + x = x(x + 1)`, `x² + 1 = (x + 1)²`은 모두
일차 인수를 가지므로 f̄의 인수가 될 수 없다. 나머지 `x² + x + 1`로
나누면

`x⁵ + x² + 1 = (x² + x + 1)(x³ + x²) + 1`

이므로 이것도 인수가 아니다. 5차 다항식이 비상수인 두 인수로 분해된다면
적어도 한 인수의 차수는 1 또는 2이다. 따라서 f̄는 기약이다. f의 최고차항
계수는 1이므로 정리 4.25에 의해 f는 ℚ[x]에서 기약이다.

아래에서는 축약, 두 원소에서의 값, 나눗셈에 해당하는 항등식을 확인한다.
기약성 전체를 Lean으로 증명한 것은 아니다.
-/

section Example04_05_6

open Polynomial

example :
    (X ^ 5 + 8 * X ^ 4 + 3 * X ^ 2 + 4 * X + 7 : Polynomial ℤ).map
        (Int.castRingHom (ZMod 2)) = X ^ 5 + X ^ 2 + 1 := by
  simp
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2)) h
  linear_combination (X ^ 4 * 4 + X ^ 2 + X * 2 + 3) * h2

example : (X ^ 5 + X ^ 2 + 1 : Polynomial (ZMod 2)).eval 0 = 1 ∧
    (X ^ 5 + X ^ 2 + 1 : Polynomial (ZMod 2)).eval 1 = 1 := by
  norm_num
  decide

example : (X ^ 5 + X ^ 2 + 1 : Polynomial (ZMod 2)) =
    (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2) + 1 := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2)) h
  linear_combination -(X ^ 3 + X ^ 4) * h2

end Example04_05_6

/-!
## 4.6 ℝ[x]와 ℂ[x]에서의 기약성

복소수체의 대수학의 기본정리를 이용하면 ℂ[x]의 기약 다항식을 차수로
판별할 수 있다. 실수 계수 다항식의 기약성은 이후에 별도로 다룬다.

### 정리 4.26: 대수학의 기본정리

상수가 아닌 모든 `f(x) ∈ ℂ[x]`는 복소수 근을 갖는다. 즉 어떤 `z ∈ ℂ`에
대하여 `f(z) = 0`이다. 이를 ℂ가 대수적으로 닫힌 체(algebraically closed
field)라고 표현한다.

즉, 근을 찾기 위해 체 C에서 벗어나지 않는다
C[x]에서 n차 다항식은 정확히 n개의 근을 갖는다.

교재 4.6절, 인쇄 155쪽에는 '임의의 다항식'이라고 적혀 있으나, 예를 들어
상수 다항식 1은 근이 없다. 따라서 상수가 아니라는 조건이 필요하다.
영다항식은 모든 복소수를 근으로 갖지만 이 정리의 가정에는 포함되지 않는다.

mathlib의 `Complex.exists_root`는 `0 < f.degree`를 가정한다. `degree`는
영다항식에 별도의 값 `⊥`를 쓰므로 이 조건은 정확히 양의 차수를 뜻한다.
`Polynomial.IsRoot f z`는 `f.eval z = 0`이라는 뜻이다. 아래 증명은
mathlib에 있는 대수학의 기본정리를 사용하며 그 해석학적 증명을 재현하지 않는다.
-/

section Theorem04_26

example (f : Polynomial ℂ) (hf : 0 < f.degree) :
    ∃ z : ℂ, f.eval z = 0 := by
  obtain ⟨z, hz⟩ := Complex.exists_root hf
  exact ⟨z, hz⟩

end Theorem04_26

/-!
### 따름정리 4.27: ℂ[x]에서의 기약성

`f(x) ∈ ℂ[x]`가 기약일 필요충분조건은 `deg f = 1`이다.
차수가 2 이상이면 정리 4.26에 따라 근 a가 존재하고, 인수정리에 따라
`x - a`가 f의 인수이다. 몫도 비상수이므로 f는 기약이 아니다. 상수
다항식도 기약이 아니며, 반대로 일차 다항식은 기약이다.

Lean에서는 정방향에 대수적으로 닫힌 체에 대한 mathlib의
`IsAlgClosed.degree_eq_one_of_irreducible`을, 역방향에
`Polynomial.irreducible_of_degree_eq_one`을 사용한다. ℂ가 대수적으로
닫혀 있다는 사실은 `Complex.isAlgClosed` 인스턴스로 제공된다.
-/

section Corollary04_27

example (f : Polynomial ℂ) : Irreducible f ↔ f.degree = 1 := by
  constructor
  · exact IsAlgClosed.degree_eq_one_of_irreducible ℂ
  · exact Polynomial.irreducible_of_degree_eq_one

end Corollary04_27

/-!
### 따름정리 4.28: ℂ[x]에서의 일차 인수분해

차수가 n인 상수가 아닌 `f ∈ ℂ[x]`는 `c ≠ 0`과 복소수
`a₁, …, aₙ`에 대해 `f(x) = c(x - a₁)⋯(x - aₙ)`으로 나타난다.
근을 중복도(multiplicity)만큼 세면 인수들의 순서를 제외하고 유일하다.
예를 들어 `(x - 1)²`의 서로 다른 근은 하나이지만 중복도를 포함하면 둘이다.

교재 인쇄 155쪽의 명제에는 '기약 다항식'이라고 되어 있으나, 이어지는
증명은 임의의 상수가 아닌 다항식을 다룬다. 또한 인쇄 156쪽에서
`rᵢx + sᵢ = rᵢ(x - aᵢ)`에 맞는 근은 `aᵢ = -rᵢ⁻¹sᵢ`이다.

mathlib의 `f.roots`는 중복도를 포함한 근들의 다중집합(multiset)이다.
`IsAlgClosed.splits`와 `Splits.eq_prod_roots`는 최고차항 계수를 앞에 둔
일차 인수분해를 주고, `IsAlgClosed.card_roots_eq_natDegree`는 인수의
개수가 차수와 같음을 준다. 아래 식은 정해진 근들의 다중집합을 사용한다.
교재의 인수분해 유일성 전체를 별도로 Lean에서 증명한 것은 아니다.
-/

section Corollary04_28

open Polynomial

example (f : Polynomial ℂ) :
    f = C f.leadingCoeff * (f.roots.map fun a => X - C a).prod := by
  exact (IsAlgClosed.splits f).eq_prod_roots

example (f : Polynomial ℂ) : f.roots.card = f.natDegree := by
  exact IsAlgClosed.card_roots_eq_natDegree

end Corollary04_28

/-!
### 보조정리 4.29: 실수 계수 다항식의 켤레근

`f ∈ ℝ[x]`이고 `a + bi ∈ ℂ`가 f의 근이면 켤레복소수
`a - bi`도 근이다. 실수 계수는 켤레를 취해도 변하지 않으므로
`f(conj z) = conj (f(z))`이다. 교재는 f의 기약성을 가정하지만,
이 성질에는 기약성이 필요하지 않다.

`Polynomial.aeval z f`는 실수 계수를 복소수로 옮겨 z에서 계산한 값이다.
mathlib의 `Polynomial.aeval_conj`를 사용한다.
-/

section Lemma04_29

open Polynomial ComplexConjugate

example (f : Polynomial ℝ) (z : ℂ) (hz : aeval z f = 0) :
    aeval (conj z) f = 0 := by
  rw [Polynomial.aeval_conj, hz, map_zero]

end Lemma04_29

/-!
### 정리 4.30: ℝ[x]에서의 기약성

`f ∈ ℝ[x]`는 기약일 필요충분조건은 f가 일차이거나,
`f = ax² + bx + c`, `a ≠ 0`, `b² - 4ac < 0`인 이차 다항식인 것이다.
여기서 `b² - 4ac`는 판별식(discriminant)이다. 실수 이차식에 실근이
없을 필요충분조건은 판별식이 음수인 것이며, 차수가 2인 다항식이
기약일 필요충분조건은 실근이 없는 것이다.

교재 증명의 핵심은 비실수 근 `z`와 그 켤레 `conj z`의 곱
`(x - z)(x - conj z) = x² - 2 Re(z)x + |z|²`이 실수 계수라는 점이다.
이 실수 이차식이 f를 나누므로 기약인 f의 차수는 2를 넘지 않는다.

아래에서는 mathlib의 `Irreducible.natDegree_le_two`를 사용해 차수에
대한 필요조건과 이차식의 판별식 판정을 증명한다. 임의의 이차
다항식을 계수로 전개하는 단계까지 하나의 동치식으로 합치지는 않았다.
-/

section Theorem04_30

open Polynomial

example (f : Polynomial ℝ) (hf : Irreducible f) :
    f.natDegree = 1 ∨ f.natDegree = 2 := by
  have hpos : 0 < f.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hf)
  have hle := hf.natDegree_le_two
  omega

example (a b c : ℝ) (ha : a ≠ 0) :
    Irreducible (C a * X ^ 2 + C b * X + C c : Polynomial ℝ) ↔
      b ^ 2 - 4 * a * c < 0 := by
  let p : Polynomial ℝ := C a * X ^ 2 + C b * X + C c
  have hdeg : p.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hdeg
  change Irreducible p ↔ b ^ 2 - 4 * a * c < 0
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Polynomial.roots_eq_zero_iff_not_isRoot hp]
  have heval (x : ℝ) : p.eval x = a * (x * x) + b * x + c := by
    simp [p, pow_two]
  simp only [Polynomial.IsRoot, heval]
  constructor
  · intro h
    by_contra hn
    have hnonneg : 0 ≤ discrim a b c := by
      dsimp [discrim]
      linarith
    have hs : discrim a b c = Real.sqrt (discrim a b c) * Real.sqrt (discrim a b c) := by
      exact (Real.mul_self_sqrt hnonneg).symm
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨_, hs⟩
    exact h x hx
  · intro hd x hx
    have hs := discrim_eq_sq_of_quadratic_eq_zero hx
    have hsq := sq_nonneg (2 * a * x + b)
    dsimp [discrim] at hs
    linarith

end Theorem04_30

/-!
### 따름정리 4.31: 홀수차 실수 다항식의 실근

`f ∈ ℝ[x]`의 차수가 홀수이면 f는 실근을 갖는다. 교재에서는 기약
인수의 차수가 1 또는 2이고 전체 차수는 인수들의 차수의 합이라는 점을
사용한다. 합이 홀수이려면 일차 인수가 적어도 하나 있어야 한다.

아래 증명도 같은 생각을 따른다. mathlib의
`exists_root_of_odd_natDegree_irreducible_imp_natDegree_eq_one`에
홀수 차수인 기약 인수가 일차라는 사실을 제공한다.
-/

section Corollary04_31

open Polynomial

example (f : Polynomial ℝ) (hf : Odd f.natDegree) : ∃ x : ℝ, f.eval x = 0 := by
  apply Polynomial.exists_root_of_odd_natDegree_irreducible_imp_natDegree_eq_one ?_ f hf
  intro q _ hodd hirr
  have hle := hirr.natDegree_le_two
  have hpos := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hirr)
  obtain ⟨k, hk⟩ := hodd
  omega

end Corollary04_31



end CKKSLean4.Hungerford.Chapter04
