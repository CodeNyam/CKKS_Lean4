# 프로젝트 작업 지침

## 목적과 현재 학습 단계

- 이 저장소는 CKKS 동형암호의 수학과 동작을 이해하고, Lean 4로 정의와 정리를 형식화하며, HEAAN과 LLM 적용까지 연결하기 위한 학습 프로젝트다.
- 학습자는 [OpenMined CKKS explained 시리즈 1~5부](https://openmined.org/blog/ckks-explained-part-5-rescaling/)를 공부했다. 개별 개념은 일부 이해하지만 전체 구조를 잡고 실제 코드를 다루는 경험이 더 필요하다. 이미 완전히 이해했다고 가정하지 않는다.
- 학습자는 Transformer 논문을 읽었고 Transformer 구조와 Attention 연산을 알고 있다. 해당 내용을 처음부터 설명해야 한다고 가정하지 말고, 요청하거나 현재 작업에 필요한 부분만 확인·복습한다.
- 기초 수학 지식에도 보충이 필요하다. 선행 지식을 당연하게 여기지 말고, 현재 주제에 필요한 개념부터 수준에 맞춰 설명한다.
- 기본 설명과 문서는 한국어로 작성한다. 주요 전문 용어는 처음 등장할 때 영어를 함께 쓰고, 코드 식별자와 수식 표기는 기존 관례를 따른다.
- 환경, 의존성, 디렉터리 및 빌드 명령이 이미 존재한다고 가정하지 말고 먼저 확인한다.

## 작업별 상세 지침

해당 작업을 시작하기 전에 관련 문서를 읽고 따른다. 작업이 여러 영역에 걸치면 해당 문서를 모두 읽는다.

- 학습 순서, 수학 교재, CKKS·Attention 커리큘럼과 체크리스트: [ai/learning-curriculum.md](ai/learning-curriculum.md)
- Lean 환경, 교재의 정의·정리 정리 방식, 증명 원칙과 검증: [ai/lean-proof.md](ai/lean-proof.md)
- 문서 작성과 수정, 문장 형식과 어투: [ai/document-writing.md](ai/document-writing.md)
- PDF 발췌, Markdown·수식·그림 추출과 검증: [ai/pdf-extraction.md](ai/pdf-extraction.md)
- 추출한 수학 교재 Markdown의 PDF 조판과 검증: [ai/pdf-typesetting.md](ai/pdf-typesetting.md)
- 서브 에이전트 실행: [ai/subagents.md](ai/subagents.md)

## 자료와 작업 방식

- OpenMined 1~5부를 현재 학습의 출발점으로 사용하되, 블로그의 단순화를 일반 정리나 구현의 보장으로 취급하지 않는다. 중요한 수학적·구현상의 주장은 원 논문, 공식 문서 또는 실제 코드로 확인하고 출처를 남긴다.
- 사용자의 현재 질문에 필요한 범위부터 진행하며 기존 파일과 사용자 변경을 보존한다. 새 구조나 도구를 도입하기 전에 저장소를 확인하고, 불필요한 의존성이나 대규모 재구성을 피한다.
- 작업 결과에는 무엇을 추가하거나 변경했는지, 어떻게 실행·검증했는지, 남은 한계가 무엇인지 간결하게 설명한다.

## 셸 명령

- 셸 명령은 `/home/daiseek/.codex/RTK.md`에 따라 `rtk`를 접두어로 사용한다. 필터링되지 않은 명령이 필요하면 `rtk proxy <command>`를 사용한다.
