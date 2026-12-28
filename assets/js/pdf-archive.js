(() => {
  const box = document.querySelector('#archiv');
  const query = box.querySelector('#pdf-query');
  const topic = box.querySelector('#pdf-group');
  const groups = box.querySelectorAll('section[data-group]');
  function filter() {
    const words = query.value.toLowerCase().trim().split(/\s+/);
    let count = 0;
    for (const section of groups) {
      const match = !topic.value || section.dataset.group === topic.value;
      let visible = 0;
      for (const row of section.querySelectorAll('li')) {
        const text = row.textContent.toLowerCase();
        row.hidden = !match || !words.every(word => text.includes(word));
        if (!row.hidden) visible++;
      }
      section.hidden = !visible;
      count += visible;
    }
    box.querySelector('#pdf-count').textContent = count === 0 ? 'No matches. Change the search term or topic.' :
      count === 1 ? '1 document' : count + ' documents';
  }
  query.addEventListener('input', filter);
  topic.addEventListener('change', filter);
  box.querySelector('form').addEventListener('submit', event => event.preventDefault());
  filter();
})();
