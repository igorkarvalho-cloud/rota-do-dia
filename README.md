# Rota do dia

App web para montar a rota diária de entregas e coletas de bins e caixas (Crew #019).

- Envie prints ou a gravação de tela dos trabalhos: o app lê os cartões com OCR (Tesseract.js), direto no celular.
- Os endereços são localizados com o NYC GeoSearch e o mapa usa OpenStreetMap.
- Gera o mapa da rota (entregas em azul, coletas em vermelho, totais e avisos) e as mensagens de SMS prontas com o tempo de chegada.
- Dá para editar, reordenar e adicionar clientes.

Os dados dos clientes ficam salvos só no aparelho (localStorage). Este repositório tem apenas o código.
