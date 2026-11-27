import Mathlib.Tactic

/- Explain
- (a,b : ℕ) 임의의 자연수 a, b에 대해
- : a + b = b + a : 부터 증명할 명제
- := by 이하부터 실제 증명 작성
-/

/- 자연수 덧셈의 교환법칙을 mathlib의 정리로 확인한다. -/
/- Nat.add_comm a b : 이미 존재하는 자연수 덧셈 교환법칙으로 증명 -/
/- exact 명백하게 ~~ 으로 증명 가능하니 끝낸다. -/
theorem addition_commutes (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b

/- 정수에서 분배법칙을 이용한 간단한 다항식 항등식. -/
/- ring 환의 구조에서 나타나는 계산 규칙을 사용해 양변을 전개해 증명한다. -/
theorem square_of_sum (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

/- Addition Associativity in Ring -/
/- sorry 증명을 이어가야할 명제, sorry로 끝내면 왼쪽에 warning 표시가 뜸.-/
theorem addition_associative (a b c : ℤ) : (a+b) + c = a + (b+c) := by
  -- sorry
  exact add_assoc a b c

/- Modular Arithmetic -/
#eval 7 % 3

/- Example -/
/- decide 구체적인 숫자로 증명되면 증명을 끝낸다.-/
example : 7 % 3 = 1 := by
  decide
